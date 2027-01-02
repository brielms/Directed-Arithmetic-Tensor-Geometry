# Astra 169 · Nonlinear degree quantiles, interval rigidity and fractional digons

Directed Arithmetic Tensor Geometry (DATG) · Avenue 1 · [Exact verifier](verify_astra169.py)

## Honest scorecard

| Status | Result |
|---|---|
| **PROVED [All-N]** | A cyclic partition into three arbitrary parts gives a nonlinear quantile inequality. It proves exact CH with a checkable allowance for backward arcs, including a finite multiplicity-two theorem and a quantitative inverse theorem at the circle. The internal graphs can all contain cycles. |
| **PROVED [All-N]** | An unrestricted positive-radius theorem at either proposed limit is equivalent to global CH(3). This holds even for a uniform row and column edit metric at the circle. A recursive descent theorem localizes a failure at a four-cycle with explicit constants. |
| **DISPROVED [Counterexample]** | Uniqueness of the circle at equality in any neighborhood, nonrealizability of the nine *averages* of the ghost, and the literal positive-density claims for approximate regular pairs. |
| **PROVED [All-N]** | For the actual biregular ghost, no realization anywhere for \(263\le D<674\). For all \(D\ge263\) there are quantile, overlap and induced-cycle requirements. An explicit radius depending on \(D\) excludes it at the circle. Uniform local exclusion for the entire tail is equivalent to global exclusion of the family. |
| **PROVED [All-N]** | Fractional digons admit strict elimination by a bounded finite lift, even starting at equality. There is an exact flow formula and a strict inverse quadratic inequality on every fractional component of a minimal optimum. |
| **OPEN [Exact Barrier]** | Unrestricted CH(3), its equivalent radius statements, general equality classification, and global biregular ghost exclusion for \(D\ge674\). Order-preserving elimination is a separate question. |

### Conventions and input

A kernel has \(0\le W\), \(W+W^\top\le1\) and zero directed triangle integral. Work modulo null sets on standard atomless spaces, with total mass \(N\), usually 1. A finite oriented graph has neither digons nor loops. Write \(\delta\) for the essential minimum of outgoing mass. A positive arc means positive kernel value. For almost every such arc \(x\to y\), the supports of the outgoing row of \(y\) and incoming column of \(x\) are disjoint, by nonnegativity and Fubini. Statements about chosen points below use this almost-everywhere convention. Independent extra coordinates can split ties without changing the kernel.

I use one repository theorem, [weighted SNC, GaloisResidual.lean](../../../../DATG/Core/GaloisResidual.lean#L2475), in the following precise form. In any nonempty finite oriented graph some vertex has at least as much mass at directed distance exactly two as in its out-neighborhood. In a graph without directed triangles those second neighbors are nonneighbors. In particular some vertex has outdegree at most its number of missing neighbors, also inside every induced subgraph. No weighted CH bound is used as input.

The density convention is that of [Astra 120 §§1, 3.3](../astra120_stationary_ch3_proof_strike/report.md) and [Neon 166 §2.3](../neon166_ch3_walk_multiplicity_conic_stationary/report.md). A biregular rectangle has constant outgoing and incoming integrals relative to its two normalized measures. A finite quotient with diagonal \((1+3d_{ii})/n_i\) transfers exactly to this convention by putting a circle of relative degree \(1/3\) at each vertex. The same convention distinguishes \(3Aw\) from the repository's strengthened \((I+3A)w\).

## 1. A nonlinear law from the forbidden return strip

At displacement \(\theta\) the original return path has intermediate point \(x+z\) where
\[
 \max(\theta,2/3)<z<\min(1,\theta+1/3).
\]
Thus on the middle third its length is \(\theta-1/3\), on the last third \(1-\theta\). For a new positive arc, at least one original edge must vanish at almost every intermediate point. On the last third the opposite edge must also lose at least the added probability. Summing the strip costs directly can charge a deletion many times. The following argument charges by the **rank of a whole row**.

### 1.1 Internal degree area

In a part of mass \(a\), let \(d\) be the internal outgoing mass and put
\[
 h=a^2/2-\int d,\qquad t=d+\ell,\quad L=\int\ell,\quad \ell\ge0.
\]
Let \(Q_t(u)\) be the increasing quantile on \([0,a)\), with the **right** value at jumps, i.e. \(\inf\{s:\mu(t\le s)>u\}\). Put \(e_t(u)=(Q_t(u)-u)_+\) there, zero elsewhere. Then
\[
                 \int e_t\le h+L,\qquad
                 \int_0^a |Q_d(u)-u|\,du\le3h.                 \tag{1}
\]

First consider counting measure, \(h_f=\binom a2-\sum d\), and ranks \(0,\ldots,a-1\). Repeatedly remove an SNC vertex. Assign it the number of already removed vertices as rank. Its positive excess over rank is at most the number of arcs it sends into the remaining set, bounded by its missing pairs there. Each missing pair is charged at most once. Sorting degrees against increasing ranks only decreases positive excess, by the two-term exchange inequality for \((s-u)_+\). Adding \(\ell\) increases the cost by at most \(L\). Thus
\[
                    \sum_{k=0}^{a-1}(t_{(k)}-k)_+\le h_f+L.    \tag{2}
\]

For (1) sample \(m\) independent points in the part with normalized law. On each unordered pair independently choose a direction or absence with the prescribed probabilities. No directed triangle occurs almost surely. Conditional on its point, each degree multiplied by \(a/m\) differs from its conditional target in mean absolute error \(O(a/\sqrt m)\), including the omitted diagonal. The empirical quantiles of the targets converge in \(L^1\) to \(Q_d\). Indeed the area between two increasing quantile graphs is the area between their distribution functions by horizontal slicing, and expected pointwise empirical distribution error is at most \(1/(2\sqrt m)\) in probability units. Sorting is an \(L^1\) contraction by exchange. Multiply (2) for \(\ell=0\) by \((a/m)^2\) and pass to the limit, with rank mesh error at most \(a^2/m\). The signed integral of \(Q_d-u\) is \(-h\), giving the second assertion. Finally \(Q_t\ge Q_d\) and their integral difference is \(L\).

### 1.2 Three parts of any sizes, arbitrary backward arcs

Partition cyclically into nonempty parts. In each cyclic notation \(A,B,C\) of masses \(a,b,c\), for \(x\in A\) write \(r_A(x)\) for its outgoing mass to \(B\), \(s_A(x)\) for its incoming mass from \(C\), and \(\ell_A(x)\) for its outgoing mass to \(C\). Form \(d_A,t_A,h_A,L_A\) as above and write \(H=\sum h_A,\ L=\sum L_A\). For any lower bound \(m\le\delta\) put
\[
 u_A(x)=b-m+t_A(x),\qquad
 E_{AB}=\int_A e_{t_B}(u_A(x))\,dx + E_{AB}^{\rm end},\qquad
 E_{AB}^{\rm end}=\int_{\{u_A\ge b\}}(m-u_A)_+ .
\]
In counting measure take integer \(m\), ordinary degrees and the zero-based version of \(e\) in (2), extended by zero. Then
\[
 \boxed{3N(m-N/3)+2H\le 2L+\sum E_{AB}.}                      \tag{3}
\]
In counting measure use \(H=\sum h_f\) and **add \(N\) to the left**.

**Proof.** Every positive \(x\to y\) from \(A\) to \(B\) forces \(s_A(x)+r_B(y)\le c\). Thus \(t_B(y)\ge m-c+s_A(x)\). At least \(m-t_A(x)=b-u_A(x)\) mass must be available for this row. In particular \(u_A\ge0\). For \(u_A<b\) the right quantile is at least the threshold. For \(u_A\ge b\) use \(s_A\le c\) when \(m\le b\). If \(m>b\), there is a boundary correction as detailed below. In the interior,
\[
             s_A\le b+c-2m+t_A+e_{t_B}(u_A).                 \tag{4}
\]
At the endpoint \(u_A\ge b\) the same formula holds with the additional term \((m-u_A)_+\), since \(s_A\le c\). Its integral is the endpoint term above. It vanishes whenever \(m\le b\). This convention also works for rows with no outgoing cross-edge.

Integrate (4) with this convention and use \(\int_A s_A=\int_C r_C\ge cm-c^2/2+h_C-L_C\). This yields
\[
 (2a+c)(m-N/3)\le (a-c)(3b-N)/6-h_A-h_C+L_A+L_C+E_{AB}.
\]
Counting measure subtracts \((a+c)/2\) on the right. The size terms telescope under cyclic summation, proving (3).

**A usable density test.** If the pushforward of \(t_A\) restricted to the tested ranks \(0\le u_A<b\) has density at most \(M\) against length (multiplicity at most \(M\) for counts), (1)–(2) give
\[
 3N(m-N/3)+(2-M)H\le(2+M)L+\sum E_{AB}^{\rm end}.             \tag{5}
\]
Again add \(N\) on the left for counts. The more precise (3) works with atoms and completely arbitrary histograms. In particular the estimate does not replace a quantile evaluated at an atom by its Lebesgue average.

### 1.3 Exact stability and equality at the circle

For three equal parts \(a=N/3\) assume \(M<2\) for the \(t\)-laws and
\[
                    (2+M)L\le\lambda(2-M)H,\qquad 0\le\lambda<1.
\]
Then \(\delta\le a\), with equality **exactly** for a measure-preserving pullback of the forward circle of length \(N\) and width \(a\) within this class. More quantitatively,
\[
       3N(a-\delta)\ge(1-\lambda)(2-M)H .                      \tag{6}
\]
For \(\delta\le a\) take \(m=\delta\). Otherwise take \(m=a\) in the rank test but retain \(\delta\) in the lower bound on \(\int_C r_C\), gaining \(N(\delta-a)>0\) on the left, impossible. This last argument also gives the non-strict CH conclusion at \(M=2,L=0\).

Here are explicit inverse bounds, including the proof of rigidity. Put \(\eta=a-\delta\ge0\) and give each part a uniform increasing rank \(v_A\in[0,a]\) of \(t_A\), splitting ties. Write
\[
 T_A=3h_A+L_A,\qquad
 S_A=2[T_A+2a\eta+M(h_B+L_B)]+a\eta+L_C .
\]
We have \(\int|t_A-v_A|\le T_A\) by (1) and monotonicity of quantiles. By (4), \(\int(s_A-v_A)_+\le T_A+2a\eta+M(h_B+L_B)\). The lower bound on \(\int s_A\) gives \(\int|s_A-v_A|\le S_A\).

Use coordinate \(a-v_A\) in each successive third. The target has internal edges from higher rank to lower and forward cross-edges to higher rank. For an internal pair of ranks \(u>v\), weight the wrong direction by \(u-v\). Its total weighted mass is at most \(\int u(u-d_A)\le T_A+L_A\), because missing probability adds a nonnegative term at weight \(u\). Splitting at gap \(\rho>0\), internal edit cost is at most
\[
                  h_A+2a\rho+2(T_A+L_A)/\rho .
\]
For an actual forward edge going to an incorrectly lower rank, (4)'s original support inequality gives
\(v_A-v_B\le |v_A-s_A|+|t_B-v_B|+\eta\).
The wrong mass is at most \(2S_A+2T_B+a\eta\), by charging the portion of the gap beyond \(\eta\) to an endpoint covering at least half (uniform opposite ranks). Hence forward edit cost is at most
\[
                   2(2S_A+2T_B+a\eta)+a\eta+L_A
\]
by the lower bound on total forward mass. Sum both displays and add \(L\) for the full \(L^1\) cost. At equality (6) forces \(H=L=0\) and letting \(\rho\downarrow0\) gives the claimed pullback. Conversely such a pullback has degree \(a\). This proof allows independent changes of coordinates inside the sectors.

**Finite test at \(I(3d+1,d)\).** Use parts of lengths \(d,d,d+1\) in cyclic order, or any partition of those sizes. If the internal-plus-backward degrees in each part occur at most twice and there are fewer than \(N/2\) backward arcs, then \(\delta\le d\). Indeed a violation permits \(m=d+1\), giving \(3N\) on the left of (5) with the counting correction and at most \(4L+N<3N\) on the right. The original interval has zero backward arcs and distinct internal scores. The conclusion also holds whenever the actual right side of (3) is less than \(3N+2H\), with no multiplicity assumption. This last test can cover highly repeated degrees. The multiplicity-two condition is a genuine restriction. A pure edit ball of radius \(N/2\) arcs would already be easy by total arc count, whereas the backward budget here leaves all internal and forward edits unrestricted.

**Weights.** For arbitrary vertex masses replace vertices by independent cells of those masses, or by circles of relative degree \(1/3\) to test \(\min_i(w_i+3w(O_i))\le N\). Apply (3) directly, including split cells if desired. For whole cells the two possible internal scores contributed by a vertex itself are 0 and \(w_i/3\), respectively. The exact quantile integral is then a finite weighted sum. The bounded-density corollary need not hold for such atomic scores.

### 1.4 A second theorem for atoms, including cyclic fibers

The following independent sufficient condition handles score distributions of unbounded multiplicity. In each rank interval \([0,a)\) choose any finite or countable collection of disjoint half-open cells \([l,l+\alpha)\). Put
\[
 \phi_A(v)=l+\alpha/3\ \text{on a cell},\qquad
 \phi_A(v)=v\ \text{elsewhere},\qquad Q_{t_A}(v)\le\phi_A(v).    \tag{7a}
\]
Use right-continuous versions. A concrete way to meet this hypothesis is to order the sector so all intercell internal edges go to lower ranks and each cell's internal outgoing mass plus leakage to the preceding sector is at most \(\alpha/3\) per point, with no leakage on the diffuse remainder. This bounds the scores pointwise in that order, hence also after sorting. Each cell may itself be a circle or a recursive four-cycle limit, with arbitrary deletions. The cross-edges to the next sector need no order assumption.

**Conclusion.** On equal thirds (7a) proves CH. At equality there are no positive-length cells in these certificates and the scores are uniform. With zero leakage equality is exactly a circle pullback. For arbitrary sizes it rules out a floor \(m>N/3\) with \(m\ge\max(a,b,c)\). In particular it proves the finite \(d,d,d+1\) conclusion with **no multiplicity restriction** under (7a), using independent vertex cells to interpret the scores. Here even a repeated internal score on a long interval can be admitted.

**Mass transport proof.** Write \(J_A=\sum\alpha^2\), so \(\int\phi_A=a^2/2-J_A/6\). For *any* real shift \(s\),
\[
 \int_0^a(\phi_B-\mathrm{id})_+(\phi_A(v)+s)\,dv
                         \le (J_A+J_B)/6,                       \tag{7b}
\]
where the positive part is zero off \([0,b)\). Push length forward by \(\phi_A+s\). In the first third of a \(B\)-cell of length \(\beta\), let its restricted measure be \(\nu\), total \(T\), and sum of squared atom masses \(U\). Use position \(z\) relative to the left end. Before any such position in the support, the preceding mass in this third is at most \(3z/2\). Indeed a source atom of mass \(\alpha\) sits one third along its translated cell, with the final \(2\alpha/3\) to its right. These final intervals for earlier atoms lie entirely before the position in question, are disjoint, and avoid the diffuse part. This argument is needed only \(\nu\)-almost everywhere. Hence
\[
 3\int z\,d\nu\ \ge\ 2\int\nu([0,z))\,d\nu(z)=T^2-U.
\]
Three times the contribution is at most
\[
 \beta T-T^2+U
 =(\beta^2+U)/2-\big((\beta-T)^2+T^2-U\big)/2 .
\]
Each source atom is counted at most once. Summation proves (7b), retaining the displayed nonnegative defects if desired.

Take \(m\le\delta\) with \(m\ge\max(a,b,c)\). In (4) use the untruncated quantile estimate \(s_A(x)\le c-m+Q_{t_B}(b-m+t_A(x))\). Its argument is nonnegative and strictly below \(b\) almost everywhere since \(t_A\le\phi_A(v_A)<a\le m\). By monotonicity it is enough to use \(\phi_B(b-m+\phi_A(v_A))\). Integrating and applying (7b) gives
\[
 cm-c^2/2+J_C/6\le\int_A s_A
 \le a(b+c-2m)+a^2/2-J_A/6+(J_A+J_B)/6 .
\]
The \(J\)'s cancel in the cyclic sum, giving \(3N(m-N/3)\le0\). For equal parts and a presumed strict failure one can take \(m=\delta\). The same argument with the sum of the retained defects divided by six added to the left gives a quantitative refinement.

At equal sizes and equality the shift is zero. Each target cell must receive its entire length as a single atom in its first third, by \(T=\beta,\ T^2=U\). Equality in the position integral forces this atom to sit at the target left endpoint. All source atoms are used, by the final summation of squared masses. Thus along each matching a source cell of length \(\alpha\) moves its left end to the right by \(\alpha/3\) without changing length. Cycling forever is impossible in a bounded rank interval. Equality in the lower integral also forces \(Q_{t_A}=\phi_A\) almost everywhere, now the identity. When \(L=0\) apply §1.3 with \(M=1\). This handles atomic fibers directly, without smoothing a discontinuous quantile.

### 1.5 An unconditional inverse estimate

For **any** equal thirds, with no histogram or leakage restrictions, put \(\eta=(a-\delta)_+\). The pullback \(W_\pi\) obtained by the rank construction of §1.3 satisfies
\[
          \boxed{\ \|W-W_\pi\|_1\le103H+50L+23N\eta.\ }         \tag{7c}
\]
The norm uses the original product measure. In particular (6) gives linear edit stability in the degree deficit on its stated class. The estimate also works for atomic scores. It controls shape and by itself does not give the sign of the gap.

**Avoiding concentration loss.** Clip \(Q_{t_B}\) at \(a\), and let \(e\) be its positive excess above rank, extended by zero outside \([0,a)\). Then \(e(u+z)\ge e(u)-z\) for \(z\ge0\). Define \(g(v)=\sup_u(e(u)-|u-v|)_+\). At each height \(y>0\), a point \(u\) with \(e(u)>y\) already contributes the interval \([u,u+e(u)-y)\) to \(\{e>y\}\). Extending each such interval equally far to the left at most doubles the union length, by considering each interval component separately. This proves \(\int g\le2\int e\) by slicing. Therefore
\[
 \int_A e(t_A+\eta)\le \int_A g(v_A+\eta)+T_A\le 2(h_B+L_B)+T_A.
\]
Use (4) at \(m=a-\eta\). Clipping is legitimate since \(s_A\le a\), and the endpoint costs zero. Consequently
\[
 \int_A(s_A-v_A)_+\le 2T_A+2a\eta+2(h_B+L_B).
\]
The cross-edit proof of §1.3 now works with \(S_A=4T_A+5a\eta+4(h_B+L_B)+L_C\), so \(\sum S_A\le16H+9L+5N\eta\).

**Linear internal cost.** In any uniform rank \(v\) on a part, set \(D_v=\int|d-v|\). Its internal edit cost against the descending order is at most \(15h+4D_v\). To see this first use a finite sample in counting units. The SNC removal order has at most \(h_f\) backward arcs and total absolute deviation of degrees from its ranks at most \(3h_f\), by the positive excess bound and signed sum \(-h_f\). The sum of rank movements from that order to the order of sampled \(v\)'s is at most \(3h_f+\sum|d_i-\operatorname{rank}_v(i)|\). The number of inverted pairs is at most twice this movement. Indeed at least one endpoint moves toward the other by at least half their initial gap, giving at most twice its movement in chargeable positions. An order reversal costs at most two edits. The original order cost at most \(3h_f\), proving the finite estimate. Pass to expected normalized costs as in §1.1. Given the sampled point, its normalized rank also converges to \(v\) in mean absolute error \(O(a/\sqrt m)\) by the binomial variance bound. Pair costs converge by expectation directly. For \(v_A\), use \(D_v\le T_A+L_A\). The three internal costs sum to at most \(27H+8L\). Adding the forward bounds in §1.3 and \(L\) gives (7c).

Conversely for any particular circular order partitioned into consecutive thirds, \(H+L\) is bounded by its edit distance, by counting missing internal pairs and reverse links. At degree floor \(a\), minimizing \(H+L\) over thirds therefore controls the distance to the circle family in both directions.

## 2. Why unconditional local stability has global strength

Let \(F\) be any kernel of mass one. Substitute it in every equal cell of \(I(k,d)\), \(k=3d+1\), using complete prescribed joins. Call the result \(T_k F\). Projecting a triangle to its cells excludes every triangle that leaves one cell. Exactly
\[
             \delta(T_k F)-1/3=(\delta(F)-1/3)/k.              \tag{7}
\]
With cells consecutive on the circle, the only disagreements possible in each row are in its own cell and the two cells at jumps \(d,d+1\). The analogous assertion holds for columns. Thus both uniform sectional errors, and hence \(L^1\), are at most \(3/k\). At \(C_4^\infty\), substitute at depth \(r\) instead. Both sectional errors are at most \(4^{-r}\), and the gap scales by \(4^{-r}\).

This proves the equivalence of **any** unrestricted positive radius at either limit with absence of strict kernel failures. The latter is equivalent to the finite conjecture \(3\delta^+<n\). A strict kernel failure samples to a strict finite one, by the sampling argument of §1 with uniform degree control (the fourth centered moment of a sum of \(m\) independent bounded centered variables is \(O(m^2)\) by expansion, so the union bound works at any fixed margin). A finite equality or violation becomes strict by putting a circle in every vertex. In fact even a non-strict failure of the *strict finite* conjecture amplifies using just a four-cycle in each vertex. A strict violation of the strengthened weighted conjecture transfers by the same circle construction with unequal cell masses. Conversely uniform weights on a finite failure violate the strengthened version.

The finite edit assertion uniform in \(d\) has the same difficulty. Given a strict kernel failure, sample a fixed strict finite failure, then replace its vertices by almost equal independent sets to obtain a strict failure of any sufficiently large order \(l\equiv1\bmod3\) (the degree error is bounded by the fixed number of vertices). Use this inside each of \(k\) consecutive groups. Compared with \(I(kl,(kl-1)/3)\), only the same three cells per row can differ. The cost is at most \(3(kl)^2/k\) and the minimum exceeds \(kl/3\).

**Equality is not unique locally.** In (7) use \(F=C_4^\infty\), the first-different-digit construction on independent uniform base-four digits with a forward step of one. It has degree \(\sum_{j\ge1}4^{-j}=1/3\). The resulting equality kernels have positive probability of a directed four-cycle among four children of one vertex, using one full successor cell and the four first digits inside it. On the circle an out-neighborhood is transitively ordered, so this probability is zero. The distinction survives pullbacks. Conversely a circle inserted at finite depth in \(C_4^\infty\) produces equality kernels with a positive-measure set of pairs having a continuum of different common-out masses inside a leaf, whereas the pure four-cycle limit has countably many common-out masses (condition on first differing digit). In fact the circle and the four-cycle limit already suffice to generate many different equality examples.

### 2.1 Local descent at a four-cycle

Here is a one-measure version with explicit constants of the core placement method of [Astra 118, A3](../astra118_datg_close_ch/report.md). Normalize temporarily to total mass 4. Suppose both in- and outdegrees are at least \(13/10\). Start with four equal parts and suppose the **total missing mass on the four prescribed joins** is at most \(1/80000\). In probability units this is \(1/1280000\). There is a measurable reassignment of at most \(1/200\) mass such that every cross-edge goes to the next part.

Indeed set \(\alpha=1/200\). Discard points missing more than \(\alpha\) in either prescribed direction. At most \(2/(80000\alpha)=\alpha\) mass is discarded. The remaining cores have masses between \(1-\alpha\) and 1. For each point record core indices with outgoing, respectively incoming, integral greater than \(\alpha\), calling the lists \(J,P\). Each has size at least two. If \(j\in J\) then \(j+1\notin P\), by the complete-up-to-\(\alpha\) link and triangle exclusion. Thus both sizes equal two. Each visible piece has mass at least \(13/10-1-5\alpha=11/40\). Antipodal \(J\) would imply \(J=P\), impossible since the combined visible mass exceeds 2 by the pair probability bound. Hence \(J=\{i,i+1\}, P=\{i-1,i\}\). Core members keep their old label by their two good links. The two own pieces sum to at most 1, so each non-own piece is at least \(2(11/40)\), subtracting the own piece from the visible total. On a forbidden edge from \(i\) to \(i-1\), the incoming list of the tail and outgoing list of the head coincide, and their combined mass exceeds 2. For a jump of two their non-own pieces share a core and sum to more than 1. Both contradict disjointness.

**Descent and recursion.** More generally at a node indexed by \(I(k,d)\) with no wrong cross-edges, let \(m_i\) be the child masses and \(g_i=\delta_i-m_i/3\) their internal gaps. Then
\[
         \delta-N/3\le \min_i\{g_i+m_i/3+\sum_{j=1}^d m_{i+j}-N/3\}
                      \le k^{-1}\sum_i g_i.                    \tag{8}
\]
Thus some child inherits at least the **absolute** parent gap. The quantitative four-cycle lemma supplies such a node even with exceptional points and imperfect joins. Any tree with these nodes, certified leaves from §1 or other CH classes, and masses tending to zero on every infinite branch satisfies CH by descent. At equality all child gaps vanish and \(m_i/3+\sum m_{i+j}=N/3\). This system forces equal masses since the integer matrix \(I+3A\) is invertible modulo 3. If each child has constant relative degree \(1/3\), all prescribed links must be full. For an infinite tree with shrinking cells and no terminal leaves the same conclusion follows by bounding the possible extra degree by the mass at depth \(r\) on each path and taking the limit. These are precise recursive equality statements. The bare \(L^1\) hypothesis alone supplies neither the two degree floors nor the terminal tests.

## 3. The three-block matrix

Write \(P=M_*/3\), so
\[
 3D P=D J-K,\qquad
 K=\begin{pmatrix}12&-66&53\\135&12&-148\\-115&98&16\end{pmatrix}.
\]
Every row sum of \(K\) is \(-1\). We may give the three blocks equal mass, retaining their normalized laws, biregularity and triangle exclusion. Each outgoing degree is then \(1/3+1/(9D)\), already a strict CH failure if realized. Column sums of \(K\) are \(32,44,-79\).

**Averages alone.** For every \(D\ge263\) split type 0 equally at the two ends of a line. In the middle put a fraction \(P_{12}\) of type 1, then all of type 2, then the remaining type 1. Use continuous order within pieces. The two comparisons involving type 0 each have probability \(1/2\) in either direction, enough for all four entries. The \(12\) comparison has probability \(P_{12}\) and the opposite has at least \(P_{21}\). Each internal comparison has probability \(1/2\). Thin forward pairs separately to the desired averages. This acyclic realization explains the importance of the two constant marginal conditions.

### 3.1 A nonlinear overlap test with internal propagation

Use the directed cycle of normalized blocks \(X\to Y\to Z\to X\), with respective biregular densities \(a,b,c\). Let \(f=P_{YX}\), \(p=P_{XX}\). For \(x\in X\) let \(U_x\subset Y\) and \(V_x\subset Z\) be the supports of its outgoing and incoming pieces. Assume
\[
  2a+b>1,\quad 2c+b>1,\quad 2a+f>1,\quad 2p>1/2.
\]
Put \(\tau=2a+b-1\). Then
\[
                   \boxed{\,2\tau>a\quad\Longrightarrow\quad
                                  a^2\ge\tau.\,}               \tag{9}
\]
There is also a two-scale requirement when \(a^2<\tau\) but \(2\tau\le a\), below.

**Proof.** We can first make the kernel deterministic, preserving all marginals. Enlarge every point by an independent uniform coordinate. On a pair use the sum of the two coordinates modulo one as a common uniform variable. In a fixed measurable ordering of the original points allocate disjoint subintervals of the prescribed lengths to the two directions. All edges project to positive original edges almost surely. Conditional integrals at either endpoint are unchanged. Thus we work with sets of exact sizes \(a,c\).

For almost every pair \(x,x'\), a positive overlap in \(U\) gives a common \(y\) whose outgoing \(Z\)-set of size \(b\) avoids both \(V\)'s, so their overlap is at least \(2c+b-1\). The reverse implication through a common \(z\) gives \(U\)-overlap at least \(\tau\). Fubini justifies both choices. Write \(R\) for this common positive-overlap relation. An internal edge \(x\to x'\) forces \(R\), because the incoming \(Y\)-set of \(x\), of size \(f\), misses both \(U\)'s. Consequently \(\mu_X(R_x)\ge2p>1/2\) almost everywhere.

For almost every \(x,z\) there is positive mass of \(w\) related to both. Inside \(U_w\) the two overlaps have size at least \(\tau\) each. If \(2\tau>a\) they intersect, so \(R\) holds for almost every pair. The mean overlap is exactly \(a^2\) by column regularity, proving (9). This argument uses the internal degree to supply common intermediaries directly and needs no measurable quotient construction.

**Application.** Take \((X,Y,Z)=(1,2,0)\). In units of \(1/(3D)\) the five entries \(a,b,c,f,p\) have numerators \(D+148,D+115,D+66,D-98,D-12\). The three positive excesses have numerators \(411,247,198\). Also \(2p>1/2\) for \(D>48\), and \(2\tau>a\) exactly for \(D<674\). Finally
\[
     (3D)^2(\tau-a^2)=-D^2+937D-21904>0
\]
on \([263,674]\) by concavity and the two endpoints. This excludes the entire half-open range \(263\le D<674\) in every geometry. The test extends the overlap method in Neon 166 beyond a directed bridge. The proof uses no vanishing cross density.

**What the threshold leaves.** Whenever \(a^2<\tau\), almost every \(x\) has disjoint partners of mass at least \(1-a^2/\tau\), by integrating the gap at that \(x\). For almost every disjoint pair \(x,z\), at least \(4p-1\) mass of internal common undirected neighbors \(w\) must obey
\[
 |U_w\setminus(U_x\cup U_z)|\le a-2\tau,\qquad
 |U_w\cap U_x|,\ |U_w\cap U_z|\ge\tau .
\]
Thus at the endpoint every such \(w\) must split its row exactly in half between two disjoint sets. There is no strict inequality argument at that endpoint.

### 3.2 Tests valid at every scale

* **Cyclic induced neighborhoods.** Fix a root of type \(i\) and split block \(j\) into outgoing, incoming and residual sets in the deterministic lift. No arc goes from outgoing to incoming. Hence the outgoing set has internal minimum outgoing mass at least
\[
                  b_{ij}=(P_{jj}+P_{ij}+P_{ji}-1)_+,
\]
in normalized block units, and the incoming set has the same internal incoming floor. For \((i,j)=(0,2),(2,0),(1,2),(2,1)\) the numerators are respectively \(46,50,34,38\) over \(3D\). In **every** uniform linear ordering of the outgoing set, at least \(b_{ij}^2/2\) mass must go backward, by integrating \((b_{ij}-s)_+\) over the last \(s\)-positions in rank coordinates. The reverse statement holds for the incoming set. Thus an acyclic neighborhood in any one of these tests is fatal even at arbitrarily large \(D\).
* **Three-sector law.** On any equal geometric thirds, independent of the type blocks, use \(m=1/3\) in (3) and retain the extra floor in the lower bound on \(\int r_C\). Realization forces \(\sum E_{AB}+2L\ge 2H+1/(9D)\). This tests actual ordered profiles, including within-type variation absent from the nine numbers. In particular the entire class of §1.3 is excluded.
* **Fixed-\(D\) local exclusion.** Around any kernel of constant indegree \(1/3\), the equal-type realization has \(L^1\) distance at least \(155/(27D)\) by integrating the absolute column discrepancies. The closed ball of radius \(5/D\) suffices. This particular bound is linear. It concerns the equal-type measure, not arbitrary changes of type weights.
* **Arbitrary type masses.** A uniform-in-the-masses lower bound at fixed \(D\) is \(1/(270D)\) against any constant-outdegree-\(1/3\) reference. For a probability vector \(w\) of type masses the outgoing discrepancy is \(\sum_i w_i|(Kw)_i|/(3D)\). Set \(S=\{i:w_i\ge1/30\}\). For all three indices, \(\|K^{-1}\|_\infty=1\) by the explicit inverse in Astra 120 §3.3 (or the products in the verifier), so \(\|Kw\|_\infty\ge1/3\). For a pair, the principal inverse has maximum absolute row sum below \(1/40\) by the two-by-two formula. The restricted product therefore has maximum absolute entry at least \(40/3\) before restoring the omitted term, which costs at most \(148/30\). For a singleton the bound is \(12(1-2/30)-296/30>1/3\). In every case at least one retained row has discrepancy numerator at least \(1/3\).
* **Exact rescaling of the ghost.** Give every cell of \(T_k F\) the same type proportions as in \(F\), then group like types. Both normalized marginals become \((dJ+P)/k=(J-K/(kD))/3\). Thus any realization would yield realizations at unbounded denominators converging to the circle, and the same argument with iterated \(T_4\) works at \(C_4^\infty\). In particular a fixed radius excluding even just the whole sufficiently large tail would solve global nonrealizability. Rescaling goes only upwards in \(D\).

## 4. Exact reduction and strict finite elimination of digons

Let \(p_{ii}=0,\ p_{ij}\ge0,\ p_{ij}+p_{ji}\le1\), and forbid positive cyclic products on distinct indices. Write \(w_i>0,\ \sum w_i=1\), removing zero-weight vertices as needed. A digon means both probabilities are positive. Its two endpoints cannot be joined by a directed two-step path in either direction through a third index.

### 4.1 What approximate regularity actually supplies

Exact constant rectangles with a digon force both internal kernels to vanish by integrating a triangle through the other part. An \(\epsilon\)-regular pair alone has no such exact conclusion. For example, orient a complete pair from \(A\) to \(B\) except for a tiny subset \(S\subset A\) receiving all its links from \(B\). Put a transitive order inside \(S\) and no other internal arcs. The whole example is acyclic. If \(0<|S|/|A|<\epsilon^2/2\), both directions are regular by the subset definition, both positive, and internal density is positive. Likewise a third block \(C\) with complete \(A\to C\), and \(C\to B\) would create triangles through \(S\). Instead use \((A\setminus S)\to C\) and \(C\to B\), no links between \(S,C\). This remains acyclic and all three pairs are regular with the forbidden positive reduced product. Even densities bounded away from zero in both directions permit a tiny internal exceptional set. Start with a half-half random bipartite orientation, overwrite the links of \(S\) as above and order only \(S\) internally. Existence of regular half-half pairs follows by the independent bounded-sum exponential tail and a union bound over at most \(4^n\) subset pairs of two \(n\)-sets, each tested rectangle containing at least \(\epsilon^2 n^2\) pairs. Take initial tolerance \(\epsilon/4\) and overwrite less than \(\epsilon^2/8\) of the rows.

Here is a direct weighted regularity reduction, for clarity. On a pair of distinct parts use the two directions and absence as colors. Call the pair regular if each color density changes by at most \(\epsilon\) on all subrectangles with each side of relative size at least \(\epsilon\). Begin with an atomless partition of maximum mass \(\epsilon\). Until the total **ordered** mass of irregular distinct pairs is at most \(\epsilon\), refine every part simultaneously by its witness subsets. The energy, the sum of squared block means of the three colors weighted by rectangle masses, is at most 1. Conditional variance on each irregular rectangle gains at least \(\epsilon^4\) from its witness. Including diagonal rectangles in the energy makes refinement monotone everywhere. Thus this process stops after at most \(\lceil\epsilon^{-5}\rceil\) rounds.

Discard diagonal and irregular rectangles and directions of density below \(3\epsilon\), retaining actual densities elsewhere. For \(\epsilon<1/4\) there is no positive cyclic triple. In a proposed triple all but \(2\epsilon\) relative mass of first vertices have both required incident integrals at least \(2\epsilon\) in normalized units, by regularity. Their two positive support sets have relative masses at least \(2\epsilon\) and the third pair has positive required density between them. This contradicts zero triangle integral. The outgoing loss averaged over parts is at most \(5\epsilon\). Delete parts losing more than \(\sqrt{5\epsilon}\), of total mass at most \(\sqrt{5\epsilon}\). Each remaining row has outgoing mass at least \(\delta-2\sqrt{5\epsilon}\) before renormalization. Consequently a strict gap survives at a finite stage. Conversely the finite matrix defines an exact step kernel with independent interiors. No diagonal inference from an approximate pair is needed.

### 4.2 A uniform, strict, order-bounded lift

**Theorem.** Any such \(n\)-state instance has a finite oriented triangle-free weighted lift in which every descendant of \(i\) has outgoing mass at least
\[
                  (Pw)_i+\frac{w_i}{8m},
       \qquad 1\le m\le (64n^2)^{\binom n2}.                   \tag{10}
\]
The order is \(4nm\). This eliminates fractional digons with no gap hypothesis and improves every row. In particular the finite assertion with \(\le1/3\) is equivalent to the assertion with **strict** \(<1/3\) and to ordinary CH(3).

**Proof.** Saturate each occupied pair to total probability one without introducing a new direction. Set \(Q=64n^2\). For each digon whose weight ratio lies in \([1/(8n),8n]\), record one oriented probability. If there are \(e\) recorded numbers, the \(Q^e+1\) vectors of fractional parts of multiples \(0,\ldots,Q^e\) fall in \(Q^e\) equal boxes. Subtract two in one box to find a common \(1\le m\le Q^e\) and integer counts \(k_{ij}\) within \(1/Q\) of \(mp_{ij}\). Use complementary counts in the other direction. For a digon of more unequal weights round **up** in the direction sent by the lighter vertex and use the complement for the heavier. For pure edges use \(m,0\), for empty pairs \(0,0\).

Split each vertex into \(m\) equal classes indexed by residues. Between occupied pairs use the first \(k_{ij}\) residues of target minus source for direction \(i\to j\), orienting the rest oppositely. Both sides see their exact counts. At vertex \(i\) each comparable neighbor costs at most \(8nw_i/(Qm)=w_i/(8nm)\). An unequal neighbor can cost only the heavier endpoint, less than \(w_i/(8nm)\). Total loss is at most \(w_i/(8m)\).

Inside each class put a directed four-cycle of equally weighted vertices, giving \(w_i/(4m)\) back. Distinct classes of the same original vertex have no links. A triangle projecting to three vertices is excluded by the support condition. A triangle projecting to two would need opposite joins at the same class pair, impossible. The internal four-cycles are safe. This proves (10).

To pass from strict weighted to strict ordinary failure approximate the positive weights by rationals within the margin and use independent twins to clear denominators. The reverse implication from a finite ordinary failure uses \(p=A\), uniform weights and (10). This proof gives a finite route independent of regularity. Elimination on the *original* support preserving every row at fixed weights is false. Two equal vertices with a half-half pair have both rows \(1/4\), whereas either pure orientation has a zero row.

**An unweighted bound independent of the initial margin.** Put \(B=(64n^2)^{\binom n2}\). Sort the original masses decreasingly. Stop at the first \(k\) with \(w_{k+1}<w_k/(16nB)\), or take \(k=n\) if none occurs. Then \(w_k\ge 1/[n(16nB)^{n-1}]\). From the lift delete all descendants past \(k\), losing at most \(w_k/(16B)\) per retained row. Starting at floor \(1/3\), renormalization leaves gap at least \(\gamma=1/[16Bn(16nB)^{n-1}]\). Round the remaining at most \(4nB\) masses to multiples of \(1/R\) by floors and largest remainders, where \(R=8nB/\gamma\) is an integer. The total absolute error is at most \(4nB/R=\gamma/2\). Delete zero masses and clear denominators. Thus any \(n\)-state equality or failure gives an ordinary strict failure on \(R\) vertices. The bound is deliberately coarse and finite even with arbitrarily unequal weights.

## 5. Exact variational structure at fixed order

### 5.1 Flow optimization for a support

Fix a legal support, saturate occupied pairs, and let \(F\) be the undirected graph of flexible pairs (the prescribed two-way permissions, allowing endpoints of the probability interval). Let \(b_i\) be the outgoing mass on forced single directions. In units multiplied by \(w_i\), a flexible edge \(ij\) divides the resource \(w_iw_j\) arbitrarily between its endpoints. Hence the optimal floor is
\[
 \min_{\varnothing\ne S\subseteq V}
 \frac{\sum_{i\in S} w_i b_i+
       \sum_{ij\in F:\{i,j\}\cap S\ne\varnothing}w_iw_j}
      {w(S)}.                                                   \tag{11}
\]
Necessity is summation. For sufficiency send each edge's supply through a node to its two endpoints and request \(w_i(t-b_i)_+\) at each vertex. The source-edge capacities are the supplies, incidence capacities unlimited and vertex-sink capacities the requests. The cut conditions for saturating all requests are exactly that each subset's demand be covered by incident supply, obtained from (11) on its positive-demand members. Unused resources can go either way.

### 5.2 Forest, prices and a strict quadratic law

Suppose a finite strict failure exists. Choose minimum order \(n\), maximize the floor \(t\) at that order, then minimize the number of genuinely fractional pairs. Compactness gives the maximum since the equations on supports are closed. All maximizing weights have full support by minimality. Saturation as above preserves optimality and cannot increase the number of fractional pairs.

For the maximizing matrix \(P\) there are unique primal and dual probability vectors \(w,\lambda\), both positive, with
\[
            Pw=t\mathbf1,\quad P^\top\lambda=t\mathbf1,
            \quad B=P^{-1},\quad \mathbf1^\top B=\lambda^\top/t .
\]
Indeed at a vertex of the fixed-matrix optimal LP in \((w,t)\) the normalization and all \(n\) row constraints must be tight and independent since every weight is positive. This gives uniqueness (all optimal vertices solve the same full-rank system), and implies \(P\) invertible since its range contains \(\mathbf1\) and the bordered system is nonsingular. LP duality and positivity of \(w\) give the dual equations. A zero dual coordinate would allow motion along \(Be_i\) preserving total weight and improving just row \(i\), contradicting uniqueness. This also shows that **any** maximizer at this order has all rows tight.

1. **Price equality.** On each fractional pair \(\lambda_i/w_i=\lambda_j/w_j\). Indeed near \(P\) the two positive normalized inverse solutions persist, so the value is \(1/(\mathbf1^\top P^{-1}\mathbf1)\). Its derivative in a direction \(\Delta\) is \(\lambda^\top\Delta w\). Vary the two probabilities oppositely. More generally any legal one-sided transfer toward \(i\) requires \(\lambda_i/w_i\le\lambda_j/w_j\).
2. **Forest.** A cycle of fractional edges permits circulation of the same amount of \(w_iw_j\)-resource around it, preserving every row until a probability hits an endpoint. This contradicts the last minimization. Also the forest cannot be connected. Otherwise \(\lambda=w\), and the associated step kernel has both degrees \(t>1/3\) everywhere. Sampling with uniform control in both directions contradicts SNC, which gives a vertex with \(2d^++d^-\le n-1\).
3. **Strict curvature on a whole component.** For each fractional component \(C\),
\[
 \boxed{ z\ne0,\quad\operatorname{supp}z\subseteq C,\quad w^\top z=0
                  \quad\Longrightarrow\quad z^\top Bz<0 .}     \tag{12}
\]
In particular for every pair \(i,j\) in that component,
\(w_j^2B_{ii}+w_i^2B_{jj}<w_iw_j(B_{ij}+B_{ji})\), even when the pair itself is absent.

**Proof of (12).** Move the weights to \(w(s)=w+sBz\). Total mass stays fixed by the price equality. Under the old probabilities the row errors from \(t\) are \(sz\). Outside \(C\) they vanish. The summed resource surplus in \(C\) is exactly
\[
                   \sum_{i\in C}w_i(s)sz_i=s^2 z^\top Bz .
\]
If positive, assign that surplus to a single vertex and restore all other rows to equality by routing zero-sum resource differences on the tree. This is feasible for sufficiently small \(s\), since every edge starts strictly inside its capacity interval. It gives a maximizer with a slack row, impossible. If zero, restore every row. The required signed transfers are continuous in \(s\), explicitly subtree sums of the resource deficits. Continue along positive \(s\) until a weight vanishes or a probability hits an endpoint. This occurs at finite distance because \(Bz\ne0\) has zero sum. At a vanishing weight take a convergent subsequence of the bounded probabilities. Either a smaller support attains the same floor or a maximizing matrix has fewer fractional pairs. Both are impossible. This proves strictness without a nondegeneracy assumption on a Hessian.

Thus the continuous variables supply both a constructive elimination algorithm with enlargement and a fixed-order test. A same-order reduction to all pure edges would require a further argument even on a single surviving tree edge.

## 6. Reproduction and scope

From the repository root run

```bash
python3 -u -B -W error tools/audit_zero_float.py studies/targets/ch/astra169_ch3_local_stability_regularity_digraphon/verify_astra169.py
```

The replay covers all 30,535 labeled oriented triangle-free graphs on five vertices in two sector partitions, an uneven ten-vertex endpoint case, weighted circle and independent cells, rank movement on four vertices, 146,853 shifted cell comparisons, and the ghost identities including the principal inverses. For all 1,699 legal four-state supports (1,150 containing digons) it checks the equal-weight flow optimum by an independent augmenting-path calculation and constructs the oriented lift with unequal weights. A separate instance uses inexact rounding and an extreme weight ratio. The tree test checks the surplus identity and resource routing, without assuming existence of a counterexample. The all-order arguments are mathematical proofs. No Lean modules were edited or checked.

The unresolved step at the circle is to control the integrated quantile charges and backward mass on **some** partition without a score hypothesis, or to force descent to smaller pieces when that fails. At the ghost, (9) uses the strict overlap threshold and leaves the possibility of split rows beyond it. At fixed order the variational laws constrain surviving trees while (10) eliminates them by increasing order. None of the finite checks establishes a general CH bound.
