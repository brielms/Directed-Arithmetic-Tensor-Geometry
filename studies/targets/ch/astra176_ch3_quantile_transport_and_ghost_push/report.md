# Astra 176 · Quantile transport, disjoint rows and fractional components

Directed Arithmetic Tensor Geometry (DATG) · [Exact replay](verify_astra176.py) · [Astra 169](../astra169_ch3_local_stability_regularity_digraphon/report.md)

## Honest scorecard

| Status | Result |
|---|---|
| **PROVED [All-N]** | A sharp two-sided transport bound for arbitrary monotone profiles, with shifts and atoms. It recovers (7b) and gives a \(3d\)-sector CH test with leakage and missing joins. Equality under the test forces the circle. A weighted four-cycle passes outside the cell class. |
| **DISPROVED [Counterexample]** | Even the SNC area bound, all ordinary upper-tail area bounds and the hereditary CH pointwise tail envelope together do not imply cyclic cancellation for abstract profiles. |
| **PROVED [All-N]** | Root averaging, first variations and a trimmed descent to proper induced sets for arbitrary finite quotient templates. A global histogram test gives descent on a subset of at most half the mass. |
| **PROVED [All-N]** | No biregular \(M_*(D)\) anywhere for **\(263\le D<1052\)**. A variance argument forces disjoint rows through integer \(1451\). Disjoint cross columns must each use a prescribed mass in the same residual strip. Mixed modules are type-balanced and give a reverse scaling theorem for the entire tail. |
| **PROVED [All-N]** | At minimum order the component projections separate every two anticomplete sets, in both directions. A same-order reduction works on any collision. At least **three** fractional components are necessary, counting isolates. Two underlying cliques suffice for strict fractional CH. |
| **OPEN [Exact Barrier]** | Unrestricted CH(3), the general hereditary area implication, ghost exclusion for \(D\ge1052\), a converse from CH failure to ghost existence, and elimination of all remaining fractional edges at fixed order. |

### Conventions

A kernel on a standard atomless space of mass \(N\) has \(W\ge0,\ W+W^\top\le1\) and zero directed triangle integral. Degrees are integrals. CH means essential minimum outgoing degree \(\delta\le N/3\). All point and support statements are almost everywhere. Finite oriented graphs with weights give independent cells, or cells containing circles of relative degree \(1/3\) for the strengthened test \(w_i+3w(O_i)\le N\) at some vertex. Circle cells use forward distance strictly between zero and one third of their circumference. A directed triangle cannot leave a cell in either substitution.

Where sets are needed, make edges deterministic by adjoining independent uniform coordinates. Give the two directions disjoint intervals of the specified lengths in a common uniform variable, the sum of the endpoint coordinates modulo one, using a measurable order to name the first endpoint. Conditional on either lifted endpoint the other coordinate supplies uniform randomness. All block marginals persist and every new triangle would project to positive factors. Fubini permits choices through positive-measure intersections.

## 1. Transport without cells

### 1.1 The two prices of moving a rank · PROVED [All-N]

Let \(q\) be any bounded nondecreasing right-continuous function on \([0,a)\). Write
\[
 P(q)=\int(q-v)_+,\qquad M(q)=\int(v-q)_+.
\]
For a second such function \(r\) on \([0,b)\), clip at \(b\) and write \(f=(\min(r,b)-\mathrm{id})_+\), extended by zero. For every real \(s\), when \(M(q)\ge\int f\),
\[
 \boxed{\int_0^a f(q(v)+s)\,dv
 \ \le\ 2\sqrt{\int f}\,(\sqrt{P(q)}+\sqrt{M(q)}).} \tag{13}
\]
The more useful linear bound, for \(u>0,\ 0<l\le1\), is
\[
 \int_0^a f(q(v)+s)\,dv\le uP(q)+lM(q)+(u^{-1}+l^{-1})\int f. \tag{14}
\]
This linear bound has no condition on \(M(q)\).

**Proof and precise range.** For \(x=v+s\) majorize the payoff by
\[
 g(x)=\sup_y\big(f(y)-u(y-x)_+-l(x-y)_+\big)_+
\]
plus the two movement costs. At height \(h>0\), every \(y\) with \(f(y)>h\) already supplies \([y,y+f(y)-h)\) in the superlevel set, since \(f\) falls at speed at most one to the right. Each interval component of length \(D\) therefore supplies at most \(D/u\) extra length on the left and \(D(1/l-1)\) on the right. Endpoints have zero length. Layer integration proves (14). Optimizing gives (13) **when \(M(q)\ge\int f\)**. In general replace its second term \(2\sqrt{M(q)\int f}\) by \(M(q)+\int f\) if \(M(q)<\int f\). Limits handle zero costs. For instance \(q=\mathrm{id}\) on the target interval at zero shift requires that correction.

The constants in (14) at \(u=1,l=1/2\) are attained together. Collapse a source interval of length \(3e\) to its one-third point and start a target interval of length \(3e\) at that image, collapsing it likewise. Take just these two intervals in their respective coordinates, translating by the shift. The payment is \(3e^2\), with \(P=e^2/2,\ M=2e^2,\ \int f=e^2/2\). In general the Astra 169 cells have \(P=J/18,\ M=4J/18\). Substitution in (14) gives exactly \((J_A+J_B)/6\). There is no partition hypothesis in (14).

### 1.2 A \(3d\)-sector inequality with a signed defect · PROVED [All-N]

Take \(3d\) equal sectors of mass \(a\), indexed cyclically, \(d\ge1\). The interior forward jumps are \(1,\ldots,d-1\), the boundary jump is \(d\), and every other nonzero jump is leakage. Write \(L\) for total leakage, \(F\) for missing mass on interior forward joins. In sector \(i\) use internal degree \(D_i\), leakage row \(\ell_i\), score \(t_i=D_i+\ell_i\), internal missing area \(h_i=a^2/2-\int D_i\), and \(P_i=P(Q_{D_i})\). Here \(Q\) is the increasing quantile with right values at jumps, using mass ranks. Set \(H=\sum h_i,\ P=\sum P_i\). Then for \(g=\delta-N/3\ge0\),
\[
 \boxed{Ng+F+\tfrac32(H-3P)\le 6L.} \tag{15}
\]
In particular \(H-3P\ge4L-2F/3\) certifies CH. Every strict failure violates this test for **every** such ordered partition.

Indeed the boundary row \(r_i\) is at least \(a+g-t_i\) plus its interior missing mass. Its incoming counterpart \(s_i\) from \(i-d\) satisfies \(s_i(x)+r_{i+d}(y)\le a\) on boundary arcs \(x\to y\), since \(i+2d=i-d\). Thus at least \(a-t_i(x)\) mass in \(i+d\) has score at least \(s_i(x)\). For \(t_i<a\) this gives \(s_i\le Q_{t_{i+d}}(t_i)\), also clipped at \(a\). For \(t_i\ge a\) just use \(s_i\le t_i\). Summing and using \(\sum\int s_i=\sum\int r_i\) gives
\[
 Ng+F+2H\le 2L+\sum_i\int f_{i+d}(t_i).
\]
Here \(f_j\) is the clipped excess from §1.1 for \(Q_{t_j}\). Increasing the score adds at most \(\int\ell_i\) to \(P_i\) and can only reduce \(M_i=h_i+P_i\), by quantile monotonicity and equality of the integrated increase. Apply (14) with \(u=1,l=1/2\). The sum costs at most \(4(P+L)+(H+P)/2\), proving (15). The interior deficit is retained even when it is concentrated on very few rows.

**Rigidity at the full threshold.** If \(H-3P\ge4L-2F/3\) and \(g=0\), the kernel is a pullback of the forward circle of width \(N/3\). In particular no density bound, zero-leakage hypothesis or strict margin in the test is needed.

Indeed all intermediate bounds in (15) must be equalities. Put \(q_i=Q_{t_i}\). Equality in the pointwise majorization in (14), and nonnegativity of its majorant \(g(x)\) from §1.1, imply
\[
 f_{i+d}(q_i(v))\ge(q_i(v)-v)_+ +\tfrac12(v-q_i(v))_+
\]
almost everywhere. Both sides are right-continuous, including the clipped endpoint of \(f\), so this holds at **every** rank below \(a\). If \(q_i(v)-v=e>0\), the image is strictly below \(a\) and the next score at that image exceeds its argument by at least \(e\). Iterating along boundary sectors would advance by at least \(e\) forever in a bounded interval. Hence all positive areas of the scores vanish. Equality in \(\sum P(q_i)\le P+L\) forces \(P=L=0\), and (15) then forces \(F=H=0\).

Now \(q_i(v)=v\) by its integral. Use the internal degree as uniform rank. Almost every internal pair is occupied, and
\(\int vD_i=\int_0^a v^2\,dv\) is the maximum obtained by sending each pair from higher to lower rank, uniquely away from ties. On the boundary \(r_i\ge a-v\) and \(s_i\le v\), so equality of the total integrals forces both bounds tight. A positive boundary arc from rank \(v\) to rank \(w\) requires \(v+a-w\le a\). All permitted pairs are therefore used up to null sets. With coordinate \(a-v\) in successive sectors these are exactly the circle edges, since all interior jumps are full and leakage vanishes.

**Strict extension.** Take an internal four-cycle with successive masses \(1,1,1,2\), full successor joins and circle interiors. The sorted scores are \(4/3,5/3,7/3\) with masses \(2,2,1\). Thus \(18P_i=16,\ 6h_i=25\). A cell covering rank zero would need length at least 4, then at least 5 by rank 2, then at least 7 by rank 4. No such envelope exists on length 5. Three copies with zero leakage and arbitrary legal boundary arcs pass (15).

### 1.3 Hereditary envelopes and their limitation

**PROVED [All-N].** On a part of mass \(a\), the following inequalities hold for the internal quantile \(q\).
\[
 \int_v^a q\le (a^2-v^2)/2,\qquad
 P(q)\le h,\qquad
 q(v)\le v+(a-v)/3\quad\text{under hereditary CH}. \tag{16}
\]
The top \(a-v\) ranks can use all lower ranks and at most half their own square. For the middle inequality, use the [repository SNC theorem](../../../../DATG/Core/GaloisResidual.lean#L2475) on successive induced remainders of a finite sample. Each removed vertex has outgoing count into the remainder at most its missing count there, as exact second neighbors cannot be adjacent. Each missing pair pays once. Sorting against zero-based ranks minimizes positive excess by two-point exchange. Normalizing by squared sample size gives the integral inequality. Indeed conditional degree and empirical rank errors have mean \(O(a/\sqrt n)\) by binomial variance with independent tie splitting, and sorting contracts absolute error. For the last inequality the upper ranks have internal minimum at least \(q(v)-v\). More generally on any retained set \(S\) this argument applies to its own degree law. On a sublevel \(S_\tau=\{D\le\tau\}\) each internal degree lies between \((D-a+|S_\tau|)_+\) and \(D\). The same rank bounds apply to incoming degrees by reversal, with the corresponding hereditary hypothesis. Hereditary CH here means the CH floor bound on every positive-mass induced restriction used in the argument.

**SNC on every tail.** In fact the upper ranks \([v,a)\) have internal quantile at least \((q(v+x)-v)_+\) in rank \(x\). Write \(B(v)\) for the missing forward capacity from these upper ranks to the lower ones, counting both absent and oppositely oriented pairs. Their own missing area is exactly \(\int_v^a(u-q(u))\,du-B(v)\), by subtracting their actual cross flow. Thus
\[
 B(v)+\int_v^a (q(u)-u)_+\,du\le \int_v^a(u-q(u))\,du\qquad(0\le v<a).
\]
Dropping the cut term, one may integrate the two integrands against any bounded nonnegative nondecreasing rank weight, by layer integration. The same argument after reversal gives the incoming family. In particular, equality of the two scalar integrals at an interior rank forces a complete descending join. If the part itself has a positive CH gap, the lower ranks then inherit its entire minimum degree and have strictly smaller mass. The example below passes all these scalar tail tests after dropping the cut term. In a partial final portion of a cell the integral of \((q-u)_++q-u\) cannot exceed the larger of its value for the whole cell and zero, by the single sign change.

A useful unconditional recursive form follows immediately. If \(q(v)>v+(a-v)/3+\epsilon\), the upper ranks induce a failure with absolute gap greater than \(\epsilon\). For a finite weighted model, splitting ties or a cell is allowed in the kernel version. For descent by vertex count use whole vertex sets.

**DISPROVED [Counterexample].** The three scalar restrictions (16) do not force the cyclic transport inequality \(\sum\int f_B(q_A)\le2\sum h_A\). On length 10 take eight consecutive unit cells starting at phase \(0,1/3,2/3\) respectively, and use the identity elsewhere. On each cell starting at \(b\) use height \(b+9/25\). Every tail has nonpositive integral of \(q-v\), since even a whole cell has negative mean and dropping its lower ranks only reduces the remaining average. The final identity segment has length at least \(4/3\), enough for the pointwise inequality at each left endpoint, hence throughout. Per cell \(h=7/50,\ P=81/1250\). At least 23 source cells in the three cyclic comparisons land \(9/25-1/3\) into a target cell. They contribute \(23/3>48(7/50)\). These are abstract monotone laws. No graph realization is asserted.

The open hereditary strengthening is \(3P\le h\). It is already as strong as CH on constant laws, since \(3q^2\le a^2-2aq\) then means \(q\le a/3\). For a general law it would imply CH by the same comparison with its minimum. Equation (15) isolates exactly where this stronger area information suffices and what leakage costs.


## 2. Choosing sectors and descending when the test fails · PROVED [All-N]

### 2.1 Root and swap formulas

Use a deterministic kernel. A root \(v\) gives \(A=O_v,\ B=R_v,\ C=I_v\), with \(R_v\) the nonneighbors. Write \(d^+,d^-\) for the two degrees, \(T=\int W(v,x)W(x,y)W(v,y)\,dv\,dx\,dy\), and \(U(x,y)=1-W(x,y)-W(y,x)\). Then
\[
 \int L(v)\,dv=\int ((d^+)^2+(d^-)^2)-4T,\quad
 \int H(v)\,dv=\tfrac12\int U(x,y)
 \sum_{S=O,R,I}\mathbf1_{x,y\in S_v}\,dx\,dy\,dv. \tag{17}
\]
There is no \(O_v\to I_v\). The other backward edges are the two ordered open forks, with common head or common tail. Each closed fork subtracts two copies of a transitive triangle in each count. The second identity counts unordered missing pairs in a common class. Thus the average of any linear combination gives a root with at most that cost. For unequal sizes an explicit endpoint price makes the transport test usable here.

**Unequal thirds.** Put \(m=N/3\) and \(B_0=\sum_i(m-a_i)_+^2\) for the three part masses. For \(g=\delta-m\ge0\),
\[
 Ng+\tfrac32(H-3P)\le 6L+\tfrac32 B_0.                       \tag{17a}
\]
In cyclic notation \(A,B,C\) with masses \(a,b,c\), the forward row has at least \(m-t_A\) targets, so \(v=b-m+t_A\ge0\). Each target in \(B\) has score at least \(m-c+s_A\) by the missing return path. Clip \(Q_{t_B}\) at \(m\) and if \(b<m\) append the value \(m\) on \([b,m)\). Let \(f_B\) be the resulting positive excess above rank, zero outside the enlarged interval. Then
\[
 s_A\le b+c-2m+t_A+f_B(v).
\]
For \(v<b\) use the right quantile and \(s_A\le c\). For \(v\ge b\) the appended excess or \(v\ge m\) suffices. An empty target uses just the appended interval. In the cyclic sum the polynomial terms cancel since \(\sum a(b+c-2m)+\sum a^2=Nm\). The appended area costs at most \((m-b)_+^2/2\) before (14), which applies at shift \(b-m\). This proves (17a). In particular a strict failure forces the integrated root inequality
\[
 N^2g+\tfrac32\int(H(v)-3P(v)-B_0(v))\,dv
 \le 6\left[\int((d^+)^2+(d^-)^2)-4T\right].
\]
Dropping the positive gap makes the inequality strict. This involves the actual rooted laws and the open forks alone.

For equal thirds, minimize \(L+\theta H\) for \(\theta\ge0\). With a fixed coloring the cost of putting a point in \(i\) against its surroundings is
\[
 c_i(x)=\int_{i-1}W(x,y)+\int_{i+1}W(y,x)+\theta\int_i U(x,y),
\]
where each integral is in \(y\). At a minimum, for any cycle of distinct colors \(i_1,\ldots,i_r\), \(r=2,3\),
\[
 \sum_j\operatorname*{ess\,inf}_{x\in i_j}
 (c_{i_{j+1}}(x)-c_{i_j}(x))\ge0 . \tag{18}
\]
Move equal small masses near the indicated infima. Mutual interactions change the linear approximation by \(O((1+\theta)r^2\epsilon^2)\) for mass \(\epsilon\) per move. This proves (18), including the swap case. Equivalently there are constants \(p_i\) such that assigned colors minimize \(c_i+p_i\) pointwise, by shortest paths for the three difference constraints. Without size constraints, single moves give the same rule with zero prices whenever the parts stay nonempty. Existence in the split model follows by allowing measurable color probabilities summing to one, fixing their integrals and minimizing on the weak-star compact feasible set. Pair costs are continuous there by approximation of the bounded kernels in \(L^1\) by rectangle sums. A uniform extra coordinate realizes the probabilities.

At \(\theta=1\) write \(J=\min(H+L)\). For \(g\ge0\) the inverse theorem [Astra 169 (7c)](../astra169_ch3_local_stability_regularity_digraphon/report.md#15-an-unconditional-inverse-estimate) gives \(J\le\inf_\pi\|W-W_\pi\|_1\le103J\) for circle pullbacks, using consecutive thirds for the first inequality. At this same optimizer a strict failure satisfies
\[
 3H-9P+2Ng\le12L,\qquad H-3P<4L .
\]
Thus either its internal area defect \(3P-H\) is positive or its backwards cost must pay the indicated deficit. The variational condition controls the pair cost. It does not differentiate quantiles through ties.

### 2.2 Trimming with a quotient dual

Take any finite partition into positive masses \(a_i\), with at least two parts. Choose any loopless template \(A\) with entries zero or one, and a probability vector \(\lambda\) such that
\[
 \lambda^\top(I+3A)\le\mathbf1^\top.
\]
For a cyclic interval template on \(3d+1\) vertices with jumps \(1,\ldots,d\), use the uniform vector. Write \(b_i=(Aa)_i\), \(e_i(x)=d^+_{\mathrm{external}}(x)-b_i\) on part \(i\). This is leakage **minus** missing prescribed joins. Define
\[
 C_i=\inf_{s:\,\mu_i(e_i\le s)>0}
 \left[s+\tfrac23\mu_i(e_i>s)\right],
 \qquad R=N/3-\sum_i\lambda_i(b_i+a_i/3)\ge0.
\]
Here \(\mu_i\) is the original restricted mass. If the parent has absolute gap \(g>0\), the supremum of the child gaps on nonempty sublevels in individual parts is at least
\[
                     g+R-\sum_i\lambda_i C_i.                 \tag{19}
\]
Indeed on \(\{e_i\le s\}\) one loses at most \(b_i+s\) externally and at most the discarded mass \(r\) internally. The new benchmark drops by \(r/3\) in addition to the change from parent to part. The resulting bound is \(g+N/3-b_i-a_i/3-s-2r/3\). Take suprema and average.

In particular every minimum-order finite weighted failure must have \(\sum\lambda_i C_i\ge g+R\) on every such partition by whole vertices. In a strict kernel failure, whenever \(\sum\lambda_i C_i\le R\), one can descend with arbitrarily small absolute loss. On a recursive tree use summable errors below half the original gap. Shrinking masses then force termination since the gap never exceeds the remaining mass. This works with wrong arcs even if a few rows have maximal leakage. For example a part with external surplus only on mass \(r\) and external deficit at least \(2r/3\) elsewhere has \(C_i\le0\) regardless of the magnitude of the surplus. The same proof permits different templates and duals at every node.

**A quantitative descent using just the global degree histogram.** Rank the entire parent by outgoing degree \(q\). For a cut at \(v\in(0,N)\) put
\[
 D(v)=\int_v^N[u-q(u)-(q(u)-u)_+]\,du,\qquad
 G(v,d)=\int_0^v(d-2r/3)_+\,dr
       =\tfrac34\big[d_+^2-(d-2v/3)_+^2\big].
\]
If \(D(v)<G(v,(N-v)/3)\), a sublevel of the external degree on the lower ranks inherits **more than the entire absolute parent gap**. Indeed write \(e\) for the lower-to-upper outgoing degree. Its integral is at most \(B(v)\le D(v)\) by §1.3 and orientation. At retained rank mass \(v-r\), keep the lowest external scores. The internal minimum there is at least \(\delta-Q_e(v-r)-r\) for \(0<r<v\). If no improvement were possible, this would require \(Q_e(v-r)\ge (N-v)/3-2r/3\) at every such rank. Integration contradicts the hypothesis. Ties may be split, or one may keep the entire tied sublevel, which only improves the bound. In particular at the median the threshold is \(N^2/48\). Repeated successful median steps terminate because the mass at least halves while the absolute gap increases. An order-minimal weighted failure even obeys \(D(v)\ge G(v,\delta-v/3)\) at every cut between whole vertices, using whole tied external sublevels and ruling out any positive child gap in the same calculation. This gives a descent criterion even when the three-sector transport test fails on every partition.

In the four-cycle placement regime of [Astra 169 §2.1](../astra169_ch3_local_stability_regularity_digraphon/report.md#21-local-descent-at-a-four-cycle), both degree floors \(13/10\) in mass 4 and missing prescribed joins at most \(1/80000\) give a reassignment with \(e_i\le0\). Equation (19) also applies directly before reassignment whenever the trimmed costs pass. Equations (15), (18) and (19) give simultaneous necessary tests on a minimal failure. The inverse estimate alone supplies no sign for the gap or the trimmed cost. Substituting any failure in all equal cells of the cyclic interval template scales its gap by \(1/(3d+1)\) and puts it within \(3/(3d+1)\) of the circle since only the own cell and two boundary cells can differ per row.

## 3. The ghost · PROVED [All-N] in the stated ranges

Write the normalized block densities as
\[
 3DP=DJ-K,\qquad
 K=\begin{pmatrix}12&-66&53\\135&12&-148\\-115&98&16\end{pmatrix}
\]
with \(J\) here the all-ones matrix. Each block uses its own probability measure and both marginals of every rectangle are constant. Give the types equal mass in the global probability measure. The outgoing degree is \(1/3+1/(9D)\). In particular (15) requires \(6L\ge 1/(9D)+F+3(H-3P_{\rm area})/2\) in every equal \(3d\)-sector system, where \(P_{\rm area}\) denotes the sum of internal positive areas.

### 3.1 A variance obstruction and a second split

Use \(X,Y,Z=1,2,0\) in that order, with densities \(a,b,c\) on \(X\to Y\to Z\to X\). In units \(1/(3D)\) their numerators are \(D+148,D+115,D+66\), and \(p=P_{XX}, f=P_{YX}\) have numerators \(D-12,D-98\). Put
\[
 \tau=2a+b-1,\quad \sigma=2c+b-1,\quad \rho=2b+a-1.
\]
Their numerators are \(411,247,378\). Let \(U_x\subset Y,V_x\subset Z\) be the outgoing and incoming sets of \(x\in X\). Write \(R\) for positive overlap of \(U\)'s. A common \(Y\) neighbor has an outgoing \(Z\) row avoiding both \(V\)'s, hence their overlap is at least \(\sigma\). A common \(Z\) neighbor similarly forces \(U\)-overlap at least \(\tau\). Thus both positive-overlap relations coincide. Each internal arc of \(X\) gives \(R\) since an incoming \(Y\) set of mass \(f\) avoids both rows and \(2a+f>1\). Consequently \(|R_x|\ge2p\).

**Variance.** Write \(K_U(x,w)=|U_x\cap U_w|\), \(d_0=\Pr(\neg R)\). For \(z\in Z\), its outgoing set \(S_z\subset X\) has mass \(c\) and all \(U_x\), \(x\in S_z\), avoid the incoming \(Y\) set of \(z\) of mass \(b\). Hence
\[
 \int_{S_z^2}K_U=\int_Y |S_z\cap I_X(y)|^2\,dy
       \ge c^2a^2/(1-b).
\]
The pairs in \(S_z^2\) are related almost surely. Integrating in \(z\) weights each pair by \(|V_x\cap V_w|\le c\). Charging only the nonnegative excess \(K_U-\tau\mathbf1_R\) gives
\[
 \boxed{\ a^2-\tau(1-d_0)\ \ge\
             c\big(a^2/(1-b)-\tau\big).\ }                     \tag{20}
\]
In particular \(d_0>0\) if
\[
 411(2D-115)(2D-66)>(D+148)^2(D-181).
\]
The difference has coefficients \(-1,1529,-117110,7084114\) in descending powers. Its derivative is a downward quadratic positive at 263, so the minimum up to 1451 is at an endpoint. Both are positive. At 1452 the difference is negative. This forces actual disjoint partners far beyond the old mean-overlap threshold.

**Residual strip.** Fix a typical unrelated pair \(x,x'\). Both pairs of rows are disjoint. In \(Y\) put \(T=Y\setminus(U_x\cup U_{x'})\), of mass \(t=1-2a\). For \(z\in V_x\) write \(B_z=I_Y(z)\), of size \(b\), and likewise for \(z'\in V_{x'}\). Then
\[
 B_z\cap B_{z'}\subseteq T,\qquad
 |B_z\cap B_{z'}|\in\{0\}\cup[\rho,b].                         \tag{21}
\]
Indeed common incoming \(Y\) forces outgoing \(X\) overlap at least \(2c+a-1>0\). A common outgoing \(X\) point has its \(Y\) row avoiding both columns and forces the bound \(\rho\).

Every typical \(z\in V_x\) has a positive mass of partners \(z'\in V_{x'}\) in the second case of (21). Its outgoing \(X\) set has size \(c>1-2p\) since \(66>24\). It therefore meets \(R_{x'}\) in positive mass. Each such \(w\) has \(|V_w\cap V_{x'}|\ge\sigma\), giving the partners by Fubini. The argument works in reverse as well. Thus **every** column on either side uses at least \(\rho\) of \(T\).

If \(2\rho>t\), every cross pair now overlaps. Yet integrating over \(T\), the two incident masses from a single \(y\) into \(V_x,V_{x'}\) sum to at most \(b\). Hence
\[
                    c^2\rho\le t b^2/4.                        \tag{22}
\]
This is impossible since \(t<2\rho\) and \(b^2<2c^2\) for \(D\ge263\). Precisely \(2\rho>t\) means **\(D<1052\)**. Together with (20) this excludes the entire claimed range, including the original split-row region and \(914\) through \(1051\). No integrality is needed in this exclusion.

**What survives.** For any disjoint pair the fraction of overlapping cross columns is at most \(t b^2/(4c^2\rho)\) by the same product estimate. Where this is below one, disjointness propagates into \(Z\). At \(D=1052\) every disjoint pair of such columns partitions \(T\) into two halves modulo null sets, since both have mass at least \(\rho=t/2\) there. Neither (21) nor (22) rules out these halves. The original induced floors persist independently. In a block \(j\) the outgoing set of a root of type \(i\) cannot hit its incoming set, so its internal minimum is at least \((P_{jj}+P_{ij}+P_{ji}-1)_+\), with numerators \(46,50,34,38\) for \(02,20,12,21\). Integrating the excess of this floor over available final positions gives at least half its square in backward mass in every linear order.


### 3.2 Reverse scaling without assuming type alignment

A module \(S\) is a set seen uniformly by each outside point, with the outside point sending to all of it, receiving from all of it, or missing all of it. This section uses deterministic kernels. A module is mixed if it has positive mass in at least two types.

**Balance theorem.** Every mixed module meets all three types in the same relative mass \(m\). Its normalized external outgoing and incoming masses in each type are a single common number \(F\). If \(3F\le1-m\), its interior alone yields a realization at \(D'=mD\), possibly after thinning. Under this inequality \(mD\ge1052\).

Write \(m_i\) for relative masses and \(F_j,G_j\) for the exterior outgoing and incoming masses into type \(j\) as seen from the module. A missing type \(j\) would require \(P_{ij}=F_j\) for two different present types \(i\), impossible by the displayed matrix. Diagonal balance gives \(F_i=G_i\). Integrating a single interior rectangle both ways gives
\[
 m_i(P_{ij}-F_j)=m_j(P_{ij}-F_i).
\]
The reversed equation gives \((m_i-m_j)(P_{ij}-P_{ji})=0\), proving balance and then constancy of \(F\). Interior densities are exactly \((P_{ij}-F)/m\), with both marginals constant. When \(3F\le1-m\) these dominate the target at \(mD\) entrywise. If \(mD<263\), the two densities on \(1\to2\to0\) sum to more than one while \(0\to1\) is positive, impossible by the forbidden return path. Otherwise thin each rectangle by a constant factor to the target and apply §3.1. Determinization is available again if needed.

**Descent theorem.** Suppose a realization decomposes into finitely many mixed modules with complete or empty joins, at least two modules. At least one has \(3F\le1-m\). Indeed the quotient with weights \(m\) has equal incoming and outgoing mass \(F\) at each vertex. Weighted SNC gives a vertex with \(F\le1-m-2F\). Thus a smaller denominator realization exists. In the cyclic interval template with \(k=3d+1\) and full prescribed joins, the uniform average of \(3F_i+m_i\) is one, also proving descent. If every \(3F_i+m_i=1\), the masses are uniform since \(I+3A\) is invertible modulo 3. Here the reverse scaling is exact with no thinning.

There is a useful finite termination refinement. For a finite mixed partition, choose the **smallest** module among those with \(3F_i+m_i\le1\). If its mass exceeds \(1/2\), any different module has \(F_j\) either at least that mass or at most the mass outside the large module minus \(m_j\). The first possibility is impossible because incoming and outgoing masses are equal and disjoint. Thus the large module is isolated, so \(F_i=0\), and SNC on the remaining quotient supplies another eligible module, a contradiction. Consequently one can take \(m\le1/2\).

After at most \(\lfloor\log_2(D/1052)\rfloor\) such steps for \(D\ge1052\) one reaches a realization with no such decomposition or a contradiction. Thus existence anywhere in the unbounded tail is equivalent to existence of a realization irreducible under these mixed partitions, allowing real denominators. One direction is descent and the other uses the upward substitution of Astra 169, with \(k=3d+1\) equal copies and normalized marginals \((dJ+P)/k\). For integer starting parameters descent can pass to real ones. Pure modules, partial joins and kernels with no mixed decomposition remain genuine obstacles. Nothing here constructs a biregular ghost from an arbitrary strict CH failure.

## 4. Fractional components and same-order reduction

A finite matrix \(P\) has zero diagonal, nonnegative entries, \(P_{ij}+P_{ji}\le1\), and no positive directed triangle on distinct indices. Its underlying graph uses occupied pairs. A fractional edge has both directions positive. For such \(ij\), neither direction of two-step path between \(i,j\) through a third vertex is allowed. In particular **the fractional neighbors of a vertex are pairwise nonadjacent**.

Assume a strict failure exists. Take minimum order, maximize \(t=\min_i(Pw)_i>1/3\) over probability weights and legal matrices, then minimize the number of fractional edges. Saturate occupied pairs. Use all fractional components \(C_1,\dots,C_r\), including isolated vertices.

### 4.1 Joint variation and convex separation · PROVED [All-N]

Here are the fixed-order facts needed from Astra 169, with their justification. Compactness gives an optimum and minimality forces positive weights. At any vertex of the fixed-matrix optimal LP in weights and floor, all row constraints must be tight and independent together with normalization, since no weight vanishes. Hence the optimal weight is unique, \(Pw=t\mathbf1\) and \(P\) is invertible (its range contains \(\mathbf1\) and the bordered system is nonsingular). Duality gives \(P^\top\lambda=t\mathbf1\) for a probability vector. A zero dual entry would permit moving along \(P^{-1}e_i\) with zero total mass and improving just that row, impossible. Thus \(\lambda>0\). These arguments apply to every maximizer at this order. Opposite variations on a fractional edge give \(\lambda_i/w_i=\lambda_j/w_j\) by differentiating \(1/(\mathbf1^\top P^{-1}\mathbf1)\), valid locally by positivity. Write this price as \(\gamma_C\). The fractional graph is a forest since circulating equal resource \(w_iw_j\Delta P_{ij}\) around a cycle would keep all rows tight until an edge becomes pure.

Define two points of the probability simplex on \(r\) coordinates for each vertex \(j\),
\[
 h_j(C)=t^{-1}\sum_{i\in C}\lambda_i P_{ij},\qquad
 k_j(C)=t^{-1}\sum_{i\in C}w_i P_{ji}.
\]
For disjoint nonempty vertex sets \(S,T\) with **no occupied cross pair**, one has
\[
 \boxed{\operatorname{conv}h(S)\cap\operatorname{conv}h(T)=\varnothing,
 \qquad\operatorname{conv}k(S)\cap\operatorname{conv}k(T)=\varnothing.} \tag{23}
\]
Thus every independent set projects to affinely independent points, the maximum fractional degree is at most \(r\), and \(n-r\) fractional edges are subject to both separation tests. In particular every collection of fractional neighbors must have affinely independent projections even though all those neighbors share one price.

**Joint curvature.** Let \(x\) satisfy \(\sum_j h_j x_j=0\). Then \(\sum x_j=0\), and \(z=Px\) satisfies \(\sum_{i\in C}w_i z_i=0\) for each component. The joint second-order condition is
\[
              \sum_C\gamma_C\sum_{i\in C} x_i(Px)_i\le0.       \tag{24}
\]
To see it, choose a skew variation \(\Delta\) on the fractional trees with \(\Delta w=-z\). Route supplies \(-w_i z_i\) along each tree by signed subtree sums, dividing the edge flows by \(w_iw_j\). For \(P+s\Delta\) the normalized inverse solution has first weight derivative \(x\) and first value derivative zero, by the differentiated equations and uniqueness. Its second value derivative is \(2\lambda^\top\Delta x=2\sum_C\gamma_C\sum_{i\in C}z_i x_i\) by skew symmetry. Maximality proves (24). A single-component \(z\) gives the form in Astra 169 (12). We need a stronger treatment of equality on a particular cone.

**Constructive reduction.** A collision in (23) gives \(x\) equal to the difference of two convex coefficient vectors on \(S,T\). Every \(x_i(Px)_i\ge0\), since opposite signs have no edge between them. By (24) they are all zero. With \(w(s)=w+sx\) the old row errors are \(sz\). In every component their weighted sum is exactly
\[
 s\sum_{i\in C}w_i z_i+s^2\sum_{i\in C}x_i z_i=0.
\]
Route \(-s w_i(s)z_i\) on the original trees and divide by the new edge mass products. This restores all rows exactly until a probability hits an endpoint or some weight vanishes. There is finite travel since \(x\ne0\) has zero sum. At a vanishing weight take a convergent subsequence of the bounded matrices. Either outcome contradicts the selection rule. This is an explicit same-order operation requiring only a convex collision. Transposition exchanges \(w,\lambda\) and preserves optimality and the selection rule, giving the other half. Affine dependence in an independent set would give a collision by splitting its coefficient signs.

**Pure arcs forced around the forest.** Every missing pair has directed two-step witnesses in both directions. Otherwise adding a small arc would be legal and create a slack row at the same floor. In particular if \(i,j\) are fractional and \(i\to u\) is pure with \(u\) nonadjacent to \(j\), there is \(u\to v\to j\). Then \(v\to i\) would close a triangle through \(u\), while \(i\to v\) is prohibited by the fractional pair. Thus \(v\) is missing from \(i\). This gives a chordless four-cycle \(j\to i\to u\to v\to j\) in the support, allowing reverse permissions on its edges. At a leaf all incident occupied pairs apart from its tree edge are pure. The witness rule holds with directions reversed too.

### 4.2 Two underlying cliques suffice · PROVED [All-N]

We prove strict \(t<1/3\) on every support partitioned into two cliques, allowing fractional pairs even across the cut. This extends the sink proof for pure orientations in [Neon 170 §1.3](../neon170_ch3_tau_backbone_ordering/report.md). Suppose some such instance reaches a floor of at least \(1/3\). Choose minimum order within this class for that non-strict property, then maximize the floor \(t\ge1/3\) there and saturate. The class is closed under deleting vertices. Thus the same LP vertex argument as in §4.1 gives positive weights of total mass one with **every row equal to \(t\)**.

Within a clique the fractional pairs are disjoint and each such pair faces every other vertex in the same direction by two-step exclusion. Contract the pairs. The resulting tournament has no directed triangle, hence is transitive. Its last unit is a singleton or a fractional pair. Within a unit of mass \(u\) some row gets at most \(u/4\) internally, by the product bound on the pair. This settles the one-clique case.

For two cliques of masses \(a,b\) let \(U,V\) be the last units of masses \(u,v\). We show
\[
                   b\ge 7t/4-3u/16,\qquad a\ge 7t/4-3v/16. \tag{25}
\]
Choose \(i\in U\) with internal row at most \(u/4\). Its positive targets \(S\) in the other clique have mass \(s\ge t-u/4>0\). Each member of \(S\) can send back only to \(i\) in the first clique since all other vertices there send to \(i\). If \(y\in S\) sends to \(i\), every other member of \(S\) must receive from \(y\) only, since \(i\to y'\to y\to i\) is forbidden. Unless \(S\) is a singleton with a digon, its last unit therefore has no return to \(i\). Taking a low row in this unit gives \(t\le b-s+s/4\), proving (25).

In the exceptional case write \(S=\{y\}\), \(P_{iy}=p\in(0,1)\). We first show \(w_i\le t\). If \(w_i>t\), tightness precludes any pure incoming edge. All incident edges of \(i\) would be fractional, to \(y\) and possibly its mate. Their endpoints other than \(i\) are independent. For their total mass \(h\le1-w_i\),
\[
 t=w^\top Pw\le (1-w_i)^2/2-h^2/2+w_i h.
\]
For \(1/3<w_i\le1/2\) the right side is at most \(((1-w_i)^2+w_i^2)/2\le5/18\). For \(w_i\ge1/2\) it is at most \(w_i(1-w_i)\le1/4\). Both are impossible.

Consequently
\[
 b\ge w_y+t-(1-p)w_i\ge (t-u/4)/p+pt\ge2\sqrt{t(t-u/4)} .
\]
Since \(u\le1\le3t\), this gives \(b\ge t\), hence \(u\le2t\). For \(x=1-u/(4t)\in[1/2,1]\), concavity and both endpoints give \(2\sqrt{x}\ge1+3x/4\). This proves (25) also in the exceptional case.

Summing (25) gives \(u+v\ge8/9\). On \(U\cup V\) some row has internal mass at most \((u+v)/4\). Indeed if the joins go only one way take a low row of the receiving unit. If a digon crosses, its endpoints have no other cross neighbors by two-step exclusion. If opposite pure arcs cross, they cannot share an endpoint since the other two vertices in a unit form a digon. For disjoint opposite arcs, the other two cross pairs are forbidden in both directions by triangles through a unit. Thus in the mixed case the cross pairs form a matching and the underlying graph on the two units is bipartite. The weighted internal arc sum is bounded by the product of the two side masses, giving the asserted row. Hence \(t\le1-3(u+v)/4\le1/3\). Equality still requires equality in (25) on both sides, so neither singleton exception can occur (the concavity estimate is strict). Equality in the ordinary proof requires \(s=t-u/4\), all targets reached with probability one and a last unit of mass \(s\) attaining \(s/4\). This forces \(S\) to be a fractional pair and \(i\) to send purely to both. The same holds on the other side. At equality \(u+v=8/9\), and outside the two units there is only \(1/9\) total mass. Each target pair has mass \(s\ge1/3-(8/9)/4=1/9\), strictly greater since the opposite unit is positive. Thus each chosen row sends into the opposite last unit. Opposite cross directions would require a matching, and each target pair meeting the last unit must be exactly that unit (fractional pairs within a clique are units). Sending to both contradicts the matching. This proves strictness.

### 4.3 Consequence for component count · PROVED [All-N]

For \(r=1\), (23) forces a clique. For \(r=2\) project to the first coordinate of \(h\). At each vertex all its nonneighbors must lie strictly on the same side of its value, by (23) for the singleton against the full nonneighbor set. Color the vertex by that side, choosing freely if there are no nonneighbors. Every missing pair gets different colors. Thus there are two underlying cliques, excluded by §4.2. In particular a minimal optimum has \(r\ge3\), at most \(n-3\) fractional edges, and the same-order convex test applies for any number of components. It does not show that every leaf can be removed.


### 4.4 Small orders and an explicit motion · PROVED [All-N] for the structural classes

A sink strongly connected component inherits at least the original floor after restriction and normalization. On any triangle-free **underlying undirected graph**, the weighted sum over occupied pairs is at most \(1/4\). Move the total mass of any two nonadjacent positive vertices to the one with larger neighbor mass. The objective is linear along the move and does not decrease. Iteration leaves a clique of size at most two. Hence the minimum fractional row is at most \(1/4\) in this class.

For orders 2 through 5 the replay enumerates all four choices per unordered pair (absent, either pure direction, both permissions) and discards any support with a directed triangle. Among strong supports it tests every bipartition up to exchange, then checks that every survivor outside the two-clique class has triangle-free underlying graph. Together the two structural arguments cover **all probabilities and weights** through order five. A single vertex has zero row.

| Order | Legal supports | Contain digons | Strong | Strong with two-clique cover |
|---|---:|---:|---:|---:|
| 2 | 4 | 1 | 1 | 1 |
| 3 | 49 | 24 | 3 | 3 |
| 4 | 1,699 | 1,150 | 109 | 105 |
| 5 | 156,532 | 125,997 | 10,671 | 5,040 |

For a nonzero routing example use the six-cycle with half of each direction, initial weights one in counting units and \(x=e_1-e_3\) with indices from zero. The two nonadjacent vertices have identical one-component projections, with both saddle weights uniform after normalization. Here \(Px=(e_0-e_4)/2\). At \(w+sx\) move resource \(-s/2\) on each oriented path edge \(0\to1\to2\to3\to4\), with the opposite change in reverse. This restores every row to one. At \(s=1/2\) edges incident to 3 hit endpoints with all weights positive. The example tests the motion on a spanning tree of the component. Its starting floor is \(1/6\) in probability units and it is not a hypothesized minimal failure.

## 5. Reproduction and remaining questions

From the repository root run

```bash
python3 -u -B -W error tools/audit_zero_float.py studies/targets/ch/astra176_ch3_quantile_transport_and_ghost_push/verify_astra176.py
```

The replay checks 78,988 shifted transport comparisons, the two explicit profile examples, 30,535 labeled five-state rooted fork identities (all roots per graph), 252 equal-floor multisector orders, all 2,187 three-colorings of seven circle cells, and 10,000 weighted sublevel lists. It also checks the ghost polynomial, transition signs, induced floors and substitution arithmetic, the six-cycle motion and the finite support census. All arithmetic is integral or rational. The proofs above supply the all-order assertions.

The three outstanding steps are distinct. The scalar profile relaxation loses information even on every tail. A proof using it must import more internal geometry or use a partition with compensating savings. At the ghost, the second split can fit starting at 1052, and mixed-module descent does not furnish a decomposition. At fixed order (23) rules out convex collisions, but two disjoint compact convex hulls can persist in dimension two and higher. None of these barriers proves the existence of a CH counterexample.

