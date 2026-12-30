# Global bounds and stationary variance for Caccetta–Häggkvist

**Directed Arithmetic Tensor Geometry · Astra 130**  
Mathematical proofs and an [independent exact replay](verify_astra130.py). These are paper proofs with proposed Lean formalizations. No Lean run, repository revision check or CI assertion is part of this study.

## Results at a glance

All graphs are finite, loopless, simple and nonempty. \(QFree(q)\) excludes nonempty closed directed walks of length at most \(q\), equivalently cycles of those lengths. Write \(O_i,I_i\) for open out- and in-neighborhoods, \(n=|V|\), \(d\) for an integer outdegree floor, \(W=\sum w_i\) and \(\delta=\min_{w_i>0}w(O_i)\) for nonnegative masses of positive total.

| Result | Scope and exact conclusion |
|---|---|
| **B1, exact order** | \(n\ge qd+1\) for **every \(q\ge10^7,\ 1\le d\le\lfloor1001q/1000\rfloor\)**. The new range uses integer degrees. The proof counts record shortfalls and averages complementary radii, using extra internal volume to handle the boundary of the average. |
| **B2, global inequalities** | \(q\delta/W\le127/100\) for \(q\ge2\), \(\le5/4\) for \(q\ge27\), \(\le6/5\) for \(q\ge116\). Also \(W\ge(q-\sqrt{8q}+10)\delta\) for \(q\ge116\). Each bound permits the stronger minimum of \(w_i+q w(O_i)\) in place of \(q\delta\). |
| **B3, variable prices** | For prices \(0\le z_i\le1\) of sum at least two on each cycle, \(\delta\le\sum w_i[z_i-z_i(1-z_i)/5]\), with a further diagonal correction. For independent tolls \(0\le\lambda_i\le1\) and cycle toll at least \(g>0\), \(\sum w_i\lambda_i\ge(g-4\sqrt g)\delta\). The small-price leading constant is sharp. |
| **A0–A2, operator identities** | Exact arbitrary-cut formula including the entrance covariance, a Schur reward formula for \(1-C\), and a variance identity for geometric resets. For \(q\ge3\) the actual internal stationary contributions in a substitution total at most \(1/(q+1)\) under the stated internal quadratic hypothesis, with equality characterized. |
| **A3, stationary closure** | At \(q=3\), \(C\le1\) and the full supplied power window on shortcut-free bases with arbitrary qualifying interiors. This includes an unconditional recursively defined class of irregular graphs at arbitrary depth. No block density or regularity is required. Equality is characterized. Hereditary weighted CH on the recursive class also follows from existing substitution closure. |
| **A4–A5, sign search and obstructions** | 2,917 trials, 1,218 positive exact loads, no \(C>1\) or negative \(U_1,U_2\). Complete sign coverage through order seven. Eight vertices refute squared reset damping. A family excludes uniform variance improvement even at fixed integer \(\sigma\ge2\). The two score orderings occur at orders 99 and 100. |
| **R7 and P3, structural obstructions** | Real outregular graphs exhibit a radius-two loss, zero extra volume on vertices feeding the cycle, and simultaneous missing pairs or early exits. Ordinary fractional packing can equal \((d+1)/2\) at arbitrarily large girth. |

Here weighted CH means that for every nonnegative weight vector some row satisfies \(w_i+q w(O_i)\le W\). Hereditary means the same on every nonempty induced graph. When the weights vanish identically this conclusion is automatic.

The three unrestricted stationary sign questions and unrestricted CH remain open in this study. No infeasibility claim relies on an unrealized quotient. The name “core” in B1 refers to a specified strongly connected set of vertices. The proofs use the pinned inputs identified below.

## A0. Signs, cuts and the role of the stationary law

Write \(A\) for adjacency, \(M=I+qA\). Use a strong \(QFree(q)\) graph of order at least two, \(Mx=\mathbf1,\ x>0\), and the stationary probability \(m\) of \(L=M\operatorname{diag}(x)\). We use column notation for potentials and may transpose probability vectors to act from the left. Set
\[
 \sigma=\sum x_i,\quad h_i=m_i/x_i=(M^\top m)_i,\quad
 C=m^\top M m=\sum_i x_i h_i^2.
\]
The equality follows from stationarity. Cauchy–Schwarz gives \(1\le\sigma C\). At \(q=3\) let \(s_i=x(O_i), t_i=x(I_i)\), and let \(r_i\) be the mass of the other vertices adjacent in neither direction. Then
\[
 r_i-s_i=\sigma-1-(t_i-s_i),\qquad
 U_\beta=\sum_i x_i h_i^\beta(r_i-s_i).
\]
The first chain has transition \(P_{ij}=A_{ij}x_j/s_i\), stationary probability \(\pi_i=m_i s_i/\sum_j m_j s_j\), and \(\Lambda=\sum\pi_i/s_i\). Thus \(U_1=S/\Lambda\) for the repository score \(S=\sum_i\pi_i(r_i-s_i)/s_i\). Individually,
\[
 U_1=\sigma-1-\sum m_i(t_i-s_i),\qquad
 U_2=C(\sigma-1)-\sum_{i\to j}x_ix_j(h_i-h_j)^2. \tag{A0}
\]
The first subtracted term is nonnegative. In fact the arc measure \(f_{ij}=m_i A_{ij}x_j\) has equal marginals \(m_i s_i\) by stationarity. The term equals \(\sum_{ij} f_{ij}(h_j/h_i-1)\), nonnegative by \(u-1\ge\log u\) and telescoping. For the second use \(\sum_{ij} f_{ij}(h_j-h_i)=0\) to expand the squares. The supplied exponent-two identity also gives \(U_2=1-C+\sum_{\{i,j\}\ {\rm nonedge}} x_i x_j(h_i-h_j)^2\), counting unordered pairs once.

Consequently **either** \(U_1\ge0\) **or** \(U_2\ge0\) forces \(\sigma\ge1\). In particular an exact load with \(\sigma<1\) has \(C>1\) and both scores strictly negative. A single positive exact load of mass at least one only settles that load. The reduction to all weights on a hereditary class is given in A3. We invoke the supplied power-window theorem for \(U_\beta\ge0\) on the entire interval \(0\le\beta\le2\) if \(C\le1\). Both endpoint scores here are strictly positive when \(C<1\), by the supplied lower bounds \(U_1,U_2\ge1-C\).

**Cut identity for any \(q\ge2\).** On a nonempty proper set \(F\) write \(X=x(F), z=m(F), p=x_F/X,\ \mu=m_F/z,\ Q=L_{FF}\). Regard these distributions as rows. Put \(\tau=1-\mu Q\mathbf1\) and \(r=m_{F^c}L_{F^cF}/(z\tau)\), the conditional entrance law. There is positive inflow by irreducibility, and stationarity gives \(\mu-\mu Q=\tau r\), proving normalization. With \(\langle u,v\rangle_p=\sum u_i v_i/p_i\),
\[
 X\mu M_{FF}\mu^\top
 =1-\tau+\|\mu-p\|_p^2-\tau\langle r-p,\mu-p\rangle_p . \tag{C1}
\]
Indeed \(Q=X M_{FF}\operatorname{diag}(p)\), so the left side equals \(\langle\mu-\tau r,\mu\rangle_p\). This exhibits the term lost by setting the entrance law equal to the load law on a general cut.

For any nonempty proper retained set \(S\), put \(F=S^c,\ G=(I-Q)^{-1}\),
\(T=L_{SS}+L_{SF}GL_{FS}\) and \(b=(1-h)_S+L_{SF}G(1-h)_F\). The inverse exists by the exit paths to \(S\). In a common finite number of steps the killed chain loses a uniformly positive fraction of mass, so the geometric series converges. Stationarity gives \(m_F=m_S L_{SF}G\), \(m_ST=m_S\). Thus \(m_S b=1-C\). For any pin \(s\in S\) there is a unique \(\phi\) with \(\phi_s=0\) and
\[
 b+(I-T)\phi=\frac{1-C}{m(S)}\mathbf1 . \tag{C2}
\]
Indeed \(T\) is stochastic by \(G L_{FS}\mathbf1=\mathbf1\), and irreducible by following successive returns to \(S\) on original paths. Solve off the pin by the same killed-chain inverse. The remaining equation follows by the stationary average since \(m_s>0\). This is the quadratic reward specialization of the supplied Kac–Poisson theorem. The quantitative estimate below comes from the resolvent on the eliminated block and controls its actual contribution to \(C\).

## A. Stationary variance under substitution

### A1. An exact identity for a chain with resets

Let \(p>0\) be a probability row on a finite set, let \(A\) be stochastic, and suppose \(A_{ij}\le Kp_j\). Use the norm
\[
 \|r\|_p^2=\sum_j r_j^2/p_j,\qquad
 \chi^2(v\Vert p)=\|v-p\|_p^2 .
\]
Suppose \(\psi A=\psi\) for a probability \(\psi\), which may have zero coordinates. For \(0<\alpha<1\), let \(\mu=(1-\alpha)p+\alpha\mu A\). This equation has a unique solution, a probability, by the convergent geometric series for \((I-\alpha A)^{-1}\). The series converges in maximum absolute row-sum norm since every power of \(A\) is stochastic.

**Reset identity.** Set \(w=(\psi-p)(I-\alpha A)^{-1}\), \(k=\sqrt{K/2}\). Then
\[
 \alpha\chi^2(\psi\Vert p)-\chi^2(\mu\Vert p)
 =\alpha(1-\alpha)(\|w\|_p^2-\alpha\|wA\|_p^2).
 \tag{A1}
\]
If \(\alpha k^2\le1\), the right side is at least
\[
 \alpha\,\frac{(1-\alpha)(1-\alpha k^2)}{(1+\alpha k)^2}\,
 \chi^2(\psi\Vert p).
 \tag{A2}
\]

Indeed, \(\psi-p=w-\alpha wA\) and \(\mu-p=\alpha(w-wA)\), the latter by multiplying both sides by \(I-\alpha A\) and using stationarity. Expanding the squares gives (A1). The row \(w\) has sum zero since \((I-\alpha A)\mathbf1=(1-\alpha)\mathbf1\). For any zero-sum row \(r\), let \(t\) be the common mass of its positive and negative parts. Cauchy–Schwarz gives \(2t\le\|r\|_p\). If \(t>0\), write \(rA=t(u-v)\), where \(u,v\) are the images of the two normalized parts. Both are probability rows bounded coordinatewise by \(Kp\). Hence
\[
 \|rA\|_p^2\le t^2(\|u\|_p^2+\|v\|_p^2)\le 2Kt^2\le k^2\|r\|_p^2.
\]
The zero case is immediate. Now \(\|\psi-p\|_p\le(1+\alpha k)\|w\|_p\) proves (A2).

### A2. A concentration theorem for arbitrary internal digraphs

Let \(q\ge3\) be an integer. Let \(B\) be a finite strongly connected \(QFree(q)\) digraph on at least two vertices. Replace each vertex \(i\) by a nonempty finite \(QFree(q)\) digraph \(F_i\), putting all arcs from \(F_i\) to \(F_j\) exactly when \(i\to j\) in \(B\). The composition \(D\) is strong. A short closed walk either stays inside one fiber or projects, after deleting internal steps, to a nonempty short closed walk in \(B\). Thus \(D\) is \(QFree(q)\).

Use \(M_H=I+qA_H\) for the load matrix of any digraph \(H\). Assume \(M_D x=\mathbf1\), \(x>0\), and write \(m\) for the stationary probability row of \(M_D\operatorname{diag}(x)\). A finite irreducible stochastic matrix has a unique positive stationary probability. In this setting existence also follows by a convergent subsequence of Cesàro averages of iterates of any probability, whose stationarity defect tends to zero by telescoping. Positivity then propagates along arcs. Subtracting the largest possible multiple of one stationary probability from another proves uniqueness, since the nonnegative stationary difference has a zero coordinate.

Put
\[
 X_i=\sum_{v\in F_i}x_v,\quad z_i=m(F_i),\quad
 S_i=\sum_{i\to j}X_j,\quad \alpha_i=1-qS_i,\quad
 \lambda_i=\alpha_i/X_i .
\]
The vector \(x^{(i)}=x|_{F_i}\) satisfies \(M_{F_i}x^{(i)}=\alpha_i\mathbf1\). In particular \(0<\alpha_i<1\), and \(X_i<1/q\) by an incoming base arc. The internal unit load is \(y_i=x^{(i)}/\alpha_i\), of mass \(\sigma_i=1/\lambda_i\). Set
\[
 p_i=x^{(i)}/X_i,\qquad A_i=M_{F_i}\operatorname{diag}(y_i),\qquad
 \mu_i=m|_{F_i}/z_i,\qquad
 \lambda'_i=\mu_i M_{F_i}\mu_i^\top .
\]
We identify a vector of masses with a row or a column as required by a product.

**Hypothesis on each fiber.** There exists a stationary probability \(\psi_i\) of \(A_i\) with \(\psi_i M_{F_i}\psi_i^\top\le1\). It suffices that one sink strongly connected component of the fiber has this property under the restricted load, since its stationary law extends by zero. There is no internal degree condition and no density threshold.

**Theorem.** Under these hypotheses,
\[
 \boxed{(q+1)\sum_i z_i^2\lambda'_i\le1.} \tag{A3}
\]
Equality holds exactly when the base is a directed \((q+1)\)-cycle and every \(\sigma_i=1\). The summands are the actual internal contributions to \(mM_Dm^\top\). They account for the nonuniform stationary laws inside the fibers.

**Proof, internal calculation.** Work in one fiber and suppress its subscript. Stationarity gives \((\psi M_F)_v=\psi_v/y_v\), hence
\[
 \chi^2(\psi\Vert p)=\sigma\psi M_F\psi^\top-1\le\sigma-1.
\]
Thus \(\sigma\ge1\) and \(0<\lambda\le1\). External arrivals have destination distribution \(p\) because the joins are complete. The internal transition block is \(\alpha A\), of row sum \(\alpha\), so stationarity restricted to the fiber gives \(\mu=(1-\alpha)p+\alpha\mu A\). In coordinates,
\[
 (\mu M_F)_v=\mu_v/x^{(i)}_v-(1-\alpha)/X,
 \qquad
 \boxed{\lambda'=\lambda+\chi^2(\mu\Vert p)/X.} \tag{A4}
\]
In particular, replacing \(\lambda'\) by \(\lambda\) in an upper bound discards a nonnegative term.

Here \(A_{uv}\le q\sigma p_v\), so (A1)–(A2) apply with \(k^2=q\sigma/2\) and \(\alpha k^2=qX/2\le1/2\). With \(b=(1-\alpha)^{-1}\) we obtain
\[
 \begin{aligned}
 1-\lambda'&\ge
 \frac{(1-\alpha)(1-\alpha k^2)}{(1+\alpha k)^2}(1-\lambda),\\
 b^2(1-\lambda')&\ge
 \frac{1-\lambda}{2(1-\alpha)(1+\sqrt{\alpha/2})^2}
 \ge \frac4{15}(1-\lambda).
 \end{aligned} \tag{A5}
\]
For the first inequality use \(\alpha(\sigma-1)/X=1-\lambda\) in (A4). The last inequality is strict if \(\lambda<1\). For \(\alpha\le1/8\) the denominator is at most \(2(5/4)^2<15/4\). For \(1/8\le\alpha\le1/3\) it is at most \(2(7/8)(17/12)^2<15/4\), since \(1/6<(5/12)^2\). This proves \(0<\lambda'\le1\) and supplies the quantitative slack needed below.

**Proof, base walk.** Set \(P_{ij}=\mathbf1_{i\to j}X_j/S_i\), and let \(\pi\) be its stationary probability. Summing the full stationarity equation by fiber gives \(z_j(1-\alpha_j)=\sum_i z_i(1-\alpha_i)P_{ij}\). Thus
\[
 z_i=\pi_i b_i/\mathbb E_\pi b,\qquad b_i=(1-\alpha_i)^{-1}.
\]
Write \(l=q+1\). Any \(l\) consecutive positions of a stationary \(P\)-walk are distinct, so \(l\pi_i\le1\) for every \(i\). Choose a set \(H\) of the \(l\) largest probabilities, let \(a=\min_{i\in H}\pi_i\), and set \(\delta=\pi(H^c)\). We need
\[
 \operatorname{Var}_\pi b\le D_*,
 \qquad D_*=\sum_i\pi_i b_i^2(1-l\lambda'_i\pi_i).
 \tag{A6}
\]
This is equivalent to (A3) by expansion. Two lower bounds are
\[
 D_*\ge\sum_i\pi_i(1-l\pi_i)\ge \delta,\qquad
 D_*\ge\sum_i\pi_i b_i^2(1-\lambda'_i)\ge\frac4{15}\mathbb E_\pi(1-\lambda).
 \tag{A7}
\]
For the first, the terms on \(H\) total at least \(a\sum_{i\in H}(1-l\pi_i)=la\delta\), and those off \(H\) at least \((1-la)\delta\). The second uses (A5).

If \(\delta\ge1/(q+2)\), then \(1\le b_i\le q/(q-1)\) gives \(\operatorname{Var} b\le1/[4(q-1)^2]<1/(q+2)\) by comparison to the midpoint. Otherwise, by the union bound, some \(q+2\) consecutive positions of the walk lie in \(H\). The only possible repeat is between the endpoints, giving a directed \(l\)-cycle on \(H\). Any chord would close a shorter cycle, so each top vertex has a unique top successor. For a stationary step \((i,j)\),
\[
 \mathbb E(1-P_{ij})=\sum_i\pi_i\Big(1-\sum_j P_{ij}^2\Big)\le3\delta.
\]
Off \(H\) the cost is at most \(\delta\). On \(H\), writing \(u\) for the probability of the unique top successor, the cost per row is at most \(1-u^2\le2(1-u)\). The stationary flow into \(H^c\) is at most \(\delta\).

Set \(d_i=qb_i-(q+1)\in[-1,1/(q-1)]\). On a step put \(t=1-\lambda_jP_{ij}\in[0,1]\). The exact relation \(\alpha_j=\lambda_jP_{ij}(1-\alpha_i)/q\) gives
\[
 d_j=-\frac{(q+1)t+d_i}{q+t+d_i},\qquad d_j^2\le d_i^2/4+t.
 \tag{A8}
\]
For clarity, at fixed \(d=d_i\) the square of the fraction is convex in \(t\). Its second derivative is
\[
 \frac{2q(q+1+d)\big((q+1)(q+d)-3d-2(q+1)t\big)}
 {(q+d+t)^4}\ge0,
\]
since the bracket is at least \((q-2)(q+1+d)\). At \(t=0\) the square is at most \(d^2/(q-1)^2\), and at \(t=1\) it equals one. Interpolating proves (A8).

Since \(t\le1-P_{ij}+1-\lambda_j\), equal marginals and (A8) imply
\[
 \operatorname{Var}_\pi b
 \le \frac{\mathbb E_\pi d^2}{q^2}
 \le\frac4{3q^2}\big(3\delta+\mathbb E_\pi(1-\lambda)\big)
 \le\frac49\delta+\frac59\frac4{15}\mathbb E_\pi(1-\lambda)\le D_* .
\]
This proves (A3). If any \(\lambda_i<1\), the second bound in (A7) is strict. If all \(\lambda_i=1\) and \(\delta>0\), the variance bound is strictly less than \(\delta\). The only remaining case has \(\delta=0\) and all \(\lambda_i=1\). Positivity of \(\pi\) forces \(B=H\), the directed \(l\)-cycle. Around it \(X_{i+1}=(1-X_i)/q\) forces \(X_i=1/l\) by iteration around the cycle, \(\lambda'_i=1\) by (A4)–(A5), and \(z_i=1/l\). This gives equality. \(\square\)

### A3. The structural consequence at three

Suppose further that \(q=3\) and the base has no arc with an alternative directed two-step walk. Its underlying simple graph is triangle-free, since an oriented triangle is cyclic or transitive. For any probability \(z\), the edge product sum is at most \(1/4\). Indeed, repeatedly merge two nonadjacent positive masses at the endpoint having larger total neighboring mass. This cannot decrease the sum and eventually leaves a clique of size at most two, where the bound is immediate. Hence
\[
 C_D=\sum_i z_i^2\lambda'_i+3\sum_{i\to j}z_i z_j
 \le 1/4+3/4=1 .
\]
Equality requires and suffices that the base be a directed four-cycle and every \(\sigma_i=1\), by (A3) and the edge sum on that cycle. In particular all the stated stationary sign implications apply. No assumption about uniformity inside a fiber was used.

This gives an unconditional recursive class. Start with singletons and allow disjoint unions and substitutions over arbitrary shortcut-free \(QFree(3)\) bases, recursively at any finite depth. Every induced nonempty subgraph is in the class by discarding empty fibers and restricting the base. Every strong member with a positive exact load satisfies \(C\le1\). To see this by induction, a strong composition on at least two nonempty blocks has a strong base. Every internal graph has a sink strongly connected component, which inherits its internal positive load and satisfies the stationary hypothesis by induction. A singleton has unit load and quadratic value one. A one-block substitution reduces to its fiber.

For completeness, weighted CH itself is preserved by substitution when it holds on every fiber and on the base. Given nonnegative weights, in each fiber choose a vertex whose internal load is at most the total fiber weight. Apply weighted CH on the base to these totals. The chosen vertex in the selected fiber has full load at most the total weight, because external joins are complete. A shortcut-free base has weighted CH at three by the known shortcut-free theorem, or directly by the following argument. A failure has a minimum nonempty induced support carrying a strictly positive failure. To see the support reduction when zero weights occur, restrict to their complement. Normalize weights to sum one, maximize the minimum load on the closed simplex, and choose a maximizer of smallest support. If its support is proper, restriction again gives a smaller failure. At an interior maximizer suppose fewer than \(n\) rows achieve the minimum. The equations that a perturbation have sum zero and change those active rows equally give at most \(n-1\) homogeneous constraints in \(n\) variables. A nonzero solution must change those rows by zero, as otherwise one sign improves the minimum. Follow the direction until a new row becomes active or a coordinate vanishes. In the latter case we have a smaller failure. In the former case repeat with the larger active set. This yields a positive exact load of total mass less than one after scaling. The minimum support is strong, since any proper sink component would itself witness a smaller failure. A singleton cannot fail. Apply the preceding quadratic result to this base with singleton fibers and use \(1\le\sigma C\), a contradiction.

### A4. Reproducible search on finite digraphs

The replay uses actual adjacency sets. Its ten main rows total 2,917 trials with 1,218 positive loads, of which ten attain \(C=1\). It rejects loops, opposite pairs and arcs whose reverses are two-step walks. Reachability from vertex zero in both directions checks strong connectivity. For every trial it solves \(Mx=\mathbf1\) and discards nonpositive solutions. Invertibility follows from \(\det M\equiv1\pmod 3\). Write \(s_i=\sum_{i\to j}x_j\). For positive loads it solves
\[
 s_i m_i=x_i\sum_{j\to i}m_j,\qquad \sum_i m_i=1 ,
\]
replacing one redundant balance equation by the normalization. The balance equations sum identically to zero and uniqueness follows from irreducibility. The integer eliminations are checked by substitution, including the omitted row via \(x_i(M^\top m)_i=m_i\). The script computes \(C,U_1,U_2\) directly and independently checks the exponent-two nonedge identity.

| Generation rule | Trials | Positive loads | \(C=1\) |
|---|---:|---:|---:|
| Anchored order 4 | 1 | 1 | 1 |
| Anchored order 5 | 2 | 2 | 0 |
| Anchored order 6 | 31 | 19 | 0 |
| Anchored order 7 | 1,269 | 425 | 3 |
| Independent blowups of directed cycles | 390 | 390 | 1 |
| Splits and subdivisions | 42 | 16 | 0 |
| \(G_{25}\) and toggles | 379 | 18 | 0 |
| Tight circulants and toggles | 295 | 89 | 5 |
| Three independent parts | 254 | 131 | 0 |
| Four independent parts | 254 | 127 | 0 |

These count trials, with possible repetitions. On every positive-load trial in this table, either \(C=1\) and \(U_1=U_2=0\), or \(U_1>U_2\ge1-C>0\). The ordering fails outside the table, as shown below.

The anchored search covers every strong \(QFree(3)\) example of order four through seven with a positive exact load, up to relabeling. A shortest directed cycle is chordless, since a chord closes a shorter directed cycle. For every candidate length \(l=4,\ldots,n\), fix such a cycle on the first \(l\) labels. Each remaining vertex is described on the cycle by a ternary word, with 0 absent, 1 pointing to the cycle and 2 receiving from the cycle. Exclude cyclic consecutive 12, which gives a triangle. Sorting the words and minimizing that sorted tuple under simultaneous rotation loses no isomorphism class. Freely assign the three possibilities on all pairs of remaining vertices. After checking strong connectivity and short cycles, one additional safe filter demands \(O_j\setminus O_i\ne\varnothing\) on every arc \(i\to j\). Otherwise \(s_i\ge s_j+x_j\), contradicting \(x_i+3s_i=x_j+3s_j\) for positive loads. Strong nontrivial examples of smaller order are impossible. Thus a counterexample to any of the three sign tests has at least eight vertices.

For the other rows let \(I(n,d)\) denote the positive jumps \(1,\ldots,d\) modulo \(n\). A toggle changes membership of one ordered pair of distinct vertices, retaining only strong \(QFree(3)\) results. Each toggle family also includes the starting graph.

* The cycle lengths are \(4,5,7\), with independent fiber sizes in \(\{1,2,3\}\) modulo rotations.
* For splits use \(n=4,5,7,10,13\), \(d=\lfloor(n-1)/3\rfloor\). Subdivide each individual \(0\to j\) of \(I(n,d)\), either alone, with the new vertex also sending to the other children of zero, or with the other parents of \(j\) also sending to it. Separately add a twin of zero with all the same parents and one outgoing arc omitted, provided a child remains. Retain strong short-cycle-free outcomes.
* The tight circulants are \(I(3d+1,d)\) for \(2\le d\le6\). The other seed is exactly `obstr25OutList` in `DATG/Targets/CH/FlagSOSCerts.lean`, encoded explicitly by `g25()` in the verifier. Its own exact load fails positivity. Deleting \(5\to6\) gives \(\sigma=36649106351/19661840450\) with \(99/100<C<1\).
* For \(k=3,4\), partition \(I(5k,2)\) by residue modulo \(k\). For a nonempty subset of \(\{0,\ldots,6\}\), replace jump 2 by jump \(k+1\) at every selected tail. Independently allow one extra jump at tail 7, of length 5 for \(k=3\) and 3 for \(k=4\). This keeps the color classes independent and produces nonconstant cross-block row counts.

### A5. Three obstructions on actual finite graphs

**The reset estimate cannot simply use a squared damping factor.** Give a five-vertex fiber \(F\) the outgoing rows \(\{1\},\{2\},\{3\},\{0,4\},\{1\}\), in order starting at zero. Substitute it for one vertex of a directed four-cycle with the remaining vertices singletons. This eight-vertex composition has
\[
 \alpha=\frac{644}{2657},\qquad
 \chi^2(\psi\Vert p)=\frac{103302645}{20173373089},\qquad
 \chi^2(\mu\Vert p)=\frac{18123284159404736}{44224744809364175075}.
\]
These follow by the two exact stationary solves in the replay, using \(p\) proportional to the internal load and \(\mu\) the conditional law of the composition. In particular
\[
 \alpha^2\chi^2(\psi\Vert p)<\chi^2(\mu\Vert p)<\alpha\chi^2(\psi\Vert p).
\]
The fiber itself is an independent blowup of a four-cycle, so its internal quadratic hypothesis holds by A3.

**Large total load does not force a uniform gap below one.** Fix integers \(d\ge2,L\ge1\), set \(N=3d+1\), and take \(I(N,d)\). Replace \(0\to1\) by \(0\to v_1\) on new vertices \(v_1,\ldots,v_L\). Each \(v_j\) sends to \(1,\ldots,d-1\) and to \(v_{j+1}\) if \(j<L\), or to \(d\) if \(j=L\). The replaced arc is simulated by a path, so the result is strong. Every closed walk through the new vertices must pass through zero, enter at \(v_1\), and return from a vertex of \(\{1,\ldots,d\}\) to zero. No such vertex sends to zero, excluding short cycles. The old vertices alone have no short cycle by the jump bound.

All outdegrees equal \(d\), so \(x\equiv1/N\), \(\sigma=1+L/N\), and \(m\) is stationary for the uniform walk on outgoing arcs. The latter follows by cancelling the constant holding probability in the second chain. Hence \(m(v_j)=m(0)d^{-j}\) and \(m(0)=m(I_0)/d\le1/d\), where \(I_0\) is the in-neighborhood of zero. The new vertices have total stationary mass at most \(1/[d(d-1)]\). Cauchy–Schwarz on the old vertices gives
\[
 C=N\sum_v m(v)^2\ge \big(1-1/[d(d-1)]\big)^2.
\]
Taking \(L=(s-1)N\) for any fixed integer \(s\ge2\) excludes every bound \(C\le1-f(\sigma)\) with \(f(s)>0\). It also excludes \(\chi^2(m\Vert x/\sigma)\le\kappa(\sigma-1)\) with a universal \(\kappa<1\), since the left side equals \(\sigma C-1\). This is a lower bound on \(C\). It does not assume the global upper bound being tested.

**The two unnormalized scores have no universal ordering.** On \(n=99,100\) vertices, start with \(I(34,11)\), replace \(0\to11\) by \(0\to34\), and let every \(i=34,\ldots,n-1\) send to its successor, with the last sending to 1. Give each such vertex ten further targets,
\[
 \begin{cases}
 \{1,\ldots,10\},&34\le i\le36,\\
 \{11,20,21,22,29,30,31,32,33,34\},&37\le i<n .
 \end{cases}
\]
The replay checks strong connectivity, \(QFree(3)\), outdegree 11, \(\sigma=n/34\), \(994/1000<C<995/1000\), and \(\min(U_1,U_2)>1\) for both orders. Direct integer comparisons give
\[
 -2<10^6(U_2-U_1)<-1\quad(n=99),\qquad
 23<10^6(U_2-U_1)<24\quad(n=100).
\]
Thus even a change by one vertex in this family reverses the ordering. Neither graph falsifies nonnegativity. The sign of \(C-1\) and nonnegativity of the two scores remain unresolved in general.

## B1. An exact linear window above the diagonal

**Theorem.** Put \(L=\lceil\log_2 q\rceil\). For integers
\[
 q\ge10^7,\qquad d=q+m,\qquad m\ge1,\qquad 1000m\le q,
 \tag{R1}
\]
a nonempty \(QFree(q)\) digraph of minimum outdegree at least \(d\) has \(n\ge qd+1\). Together with the supplied diagonal theorem this covers every positive degree through \(\lfloor1001q/1000\rfloor\). The factor is independent of \(q\). The order bound is sharp throughout. On \(I(qd+1,d)\) a nonempty sum of at most \(q\) positive jumps lies in \([1,qd]\). The conclusion also holds with \(n\) replaced by total integer mass and open load at least \(d\) on the positive support, by replacing each vertex by its mass in independent copies. This does not assert the same exact window for arbitrary real masses.

The previous backward separator count needs \(d\) units from \(2(q-j+1)\). Near the half-radius this can fail and a small backward prefix can already contain a cycle. Instead we record only **new maxima of the cumulative shortfall**. Each record will cost one and have an almost full trapped set. Some vertices feeding its cycle earn no extra forward volume. We trade their missing volume against unused ordered pairs and cancellations at other radii.

Delete arcs to make the graph exactly \(d\)-outregular. Suppose \(n\le qd\). Write \(O(S)=\bigcup_{x\in S}O_x\) and
\[
 J_j(S)=\{v:\operatorname{dist}(S,v)\le j-1\},\quad J_0(S)=\varnothing,
 \qquad H_j(x)=J_j(O_x).
\]
Thus \(H_j\) is punctured through radius \(q\). Let \(L_j(S)=J_j(S)\setminus J_{j-1}(S)\). Use any nonempty seed of size \(s\le d\). A record is an index \(2\le j\le66q/100\) at which
\((j-1)d+s-|J_j|\) strictly exceeds all its earlier values from index one onward. Put
\[
 X=J_{j-1},\quad A=L_{j-1},\quad E=L_j,\quad v=d-|E|.
\]
Then \(v\ge1\), \(|X|\le jd\), and the last \(h\) layers of \(X\) together have at most \(hd+v-1\) vertices. Subtract the earlier deficit from the one at \(j\), using integrality, or use the first deficit zero and \(s\le d\) if all layers are taken. Only rows of \(A\) can leave \(X\), and each has at least \(v\) successors inside \(X\).

### R2. Two elementary tools

In a strong set \(U\) of size \(t\) with a shortest directed cycle of length \(l\), write \(e=t-l\) and assume \(e+1<l\). At most \(3e\) vertices have more than one internal successor. Indeed the cycle is chordless. Route each of the \(e\) other vertices along one fixed distance-decreasing successor toward the cycle. For a terminal cycle vertex \(b\) with \(e_b>0\) vertices routed to it, any cycle vertex sending to that group can reach \(b\) in at most \(e_b+1\) steps through the group. It cannot be \(b\), and must be among the preceding \(e_b+1\) cycle positions since otherwise closing along the cycle gives a shorter cycle. Summing gives at most \(2e\) branching cycle vertices. Each cycle row has internal degree at most \(1+e\).

Here is the repair used below. Take disjoint sets \(P,R,Y\subseteq X\) with \(P\cup R\ne\varnothing\). The set \(R\) has at most \(\lceil3q/100\rceil\) rows each with a chosen successor in \(P\cup R\cup Y\). We have \(|Y|\le4q\), and each \(Y\)-row avoiding \(P\cup R\) has at least \(q/200\) successors in \(Y\). All \(P\)-rows have their full degree in \(P\cup Y\cup R\), with at most \(4q\) boundary rows needing \(Y\).

Hit every set of at least \(q/200\) successors in \(Y\) of those boundary and \(Y\)-rows with at most \(800(L+4)\le q/400\) points of \(Y\). Greedily one point hits at least a \(1/800\) fraction of the unhit sets by averaging. Every 800 choices more than halve the count by the binomial theorem applied to \((800/799)^{800}>2\). Initially there are at most \(8q\) sets. The numerical bound holds at \(q=10^7,L=24\) and at the start of every later dyadic band, by doubling.

Keep \(P,R\), the sample and the chosen targets in \(Y\) of rows of \(R\). Begin at unit weights. Add \(d\) at each of the chosen targets of \(R\), and at every kept \(Y\)-vertex. For each kept \(Y\)-vertex with an exit to \(P\cup R\), add \(d\) there. All other kept \(Y\)-vertices hit the sample. For a boundary row missing the sample, fewer than \(q/200\) neighbors were lost, and it has a fixed successor where that loss can be deposited. This gives a nonempty induced support with minimum weighted open load at least \(d\) and total mass at most
\[
 |X|+d(3\lceil3q/100\rceil+2q/400)+4q^2/200
 < (100/127)qd.
\]
This contradicts B2 below, proved independently of this section. Equivalently the supplied `LayeredGirth.weighted_slope_one_qFree_bound` suffices throughout B1, independently of any finite certificate in B2. Indeed \(q-6\sqrt q\ge(499/500)q>(100/127)q\) for \(q\ge10^7\). Thus such a repair configuration is impossible.

### R3. Structure of every record

If \(v\ge q/100\), take \(P=J_{j-2}\), \(R=\varnothing\), \(Y=A\) in the repair, with boundary the last layer of \(P\). If \(j=2\), instead \(X=S\) itself has internal degree at least \(v\), contradicting B2 since \(s\le d\). Hence \(v<q/100\).

Let \(T\) consist of the vertices in \(A\) with no path inside \(X\) to \(J_{j-2}\). If it is empty, order \(A\) by increasing distance to that prefix and take the first \(\lceil3q/100\rceil\) vertices, or all if fewer, as \(R\). Here \(j\ge3\), since \(A\ne\varnothing\) by \(|E|>0\). Use \(P=J_{j-3},Y=L_{j-2}\). Each retained vertex has a successor earlier or in \(P\cup Y\). A \(Y\)-row missing \(P\cup R\) has at least \(d-|A\setminus R|\ge q/200\) neighbors in \(Y\), using \(|A|<d+q/100\). The last layer of \(P\) contains all its boundary rows. This is an impossible repair.

Thus \(T\ne\varnothing\) and \(O(T)\subseteq T\cup E\). Each row has at least \(v\) successors in \(T\). Take a sink strongly connected component \(U\) of \(T\). It contains a cycle, so \(|U|\ge q+1\). Since \(|T|<d+q/100\), R2 supplies a vertex with just one internal successor in \(U\). This forces \(v=1\), \(|E|=d-1\), \(O(U)\setminus U=E\), \(|A|\le d\), and \(U\) is the unique sink component. Every record raises the previous maximum by exactly one. For \(j=2\), \(T=S\).

For \(j\ge3\) we claim \(|T|\ge d-1\). Otherwise let \(C=L_{j-2}\), \(B=C\cup(A\setminus T)\), \(F=J_{j-3}\). We have \(|B|\le2d-|T|\le q+2m\) and \(|A\setminus T|\le m\). Every \(C\)-row has at least two successors in \(B\cup F\), and each \(A\setminus T\) row has at least one, by a path to earlier layers. All of \(B\) can reach \(F\) in this set. Otherwise a sink component among vertices unable to do so has at least \(q+1\) vertices, of which at least \(q+1-m\) have internal degree at least two. R2 allows at most \(6m\). For \(j=3\) this reachability is already impossible as \(C=S\) and \(F=\varnothing\). For \(j\ge4\) order \(B\) by distance to \(F\) within \(B\cup F\). Take its first \(\lceil3q/100\rceil\) vertices, or all if fewer, as \(R\), with \(Y=L_{j-3}, P=J_{j-4}\). Every \(Y\)-row missing \(P\cup R\) has at least \(d-|B\setminus R|\ge q/200\) successors in \(Y\), since it can reach no later layer than \(C\) in one step. Again the repair contradicts B2.

In the first repair the last two layers have size at most \(2d+v\le3d\). In the second the last three have size at most \(3d+v<3d+q/100\). Both bounds are below \(4q\). In the last repair the fourth layer from the end, if present, has size at most \(4d-|T|\le4q\) since \(v=1\). Every layer preceding nonempty \(E\) is nonempty, ensuring \(R\ne\varnothing\) whenever required.

### R4. Disjointness and two ways to count a ball

Collect the distinct sets \(U\) from all records with \(|T|\ge d-1\) in the indicated range, over all allowed seeds. Call these sets cores, and write \(K\) for their number. For each choose one associated \(T_U\), with size \(t_U\in\{d-1,d\}\). Its external set \(E_U=O(U)\setminus U\) is intrinsic. Every vertex of \(T_U\) has a successor in \(T_U\) and one in \(E_U\), by \(t_U\le d\) and looplessness. All but at most \(3m\) vertices of \(T_U\) are cycle vertices of a fixed shortest cycle of \(U\) with just one successor in \(U\), and so see all of \(E_U\). Call these the common rows. This follows from the \(2e\) cycle estimate in R2 and \(t_U-l\le m\). A walk of length \(3m\) inside \(T_U\) visits a common row by girth. Thus every vertex there reaches **each** point of \(E_U\) within \(3m+1\) steps. In particular
\[
 J_s(E_U)\cap T_U=\varnothing\quad(s\le q-3m).
 \tag{R2}
\]

Distinct cores are disjoint. If intersecting and incomparable, strong connectivity gives a vertex of \(U'\cap E_U\) and one of \(U\cap E_{U'}\). They reach each other within \(3m+1\) steps in each direction, impossible. If \(U'\subsetneq U\), strong connectivity of \(U\) yields a point of \(E_{U'}\cap U\). A row common for both cores exists in \(U'\), since there are at most \(6m\) exceptions. It sees both that point and a successor in \(U'\), a contradiction. Even the selected sets \(T_U\) are disjoint. From a shared vertex one can follow a path in \(T_U\) to \(U\) and then to a vertex outside \(T_{U'}\), since \(|T_{U'}\setminus U'|\le m\). The first exit belongs to \(E_{U'}\cap T_U\). Reversing roles again produces a short cycle. In particular \(K\le n/(q+1)<d\).

For a seed \(S\) and \(1\le k\le\lfloor66q/100\rfloor\), let \(N_k(S)\) count the records through \(k\) with \(|T|\ge d-1\). A given core is counted at most once, since it is in a single layer at a record. The running maximum of the deficit starts at zero and rises exactly once per record by one. At most the record at 2 can be omitted, and then only for \(s<d-1\). Thus
\[
 |J_k(S)|\ge (k-1)d+s-N_k(S)-[s<d-1].
 \tag{R3}
\]
For each counted core \(U\), all of \(U\) is in layer \(j-1\) and **all** of \(E_U\) in layer \(j\), for one \(j\le k\). This simultaneous requirement is essential.

Consider the paired radii \(k=a,q-a\) with
\[
 a_0=\lceil 7q/20\rceil\le a\le a_1=\lfloor q/2\rfloor .
\]
Count both occurrences at equality. A root \(x\) outside all selected sets uses \(S_x=O_x\), so \(|H_k(x)|\ge kd-N_k(S_x)\). For \(x\in T_U\), put \(b=|O_x\cap T_U|\), \(F_x=O_x\cap E_U\), of size \(d-b\). The internal punctured ball has size at least \(\min(q+1,b+k-1)\). It starts with \(b\) vertices and increases by at least one until it contains a cycle, since every internal row has a successor and a return to the root is excluded. It is disjoint from \(J_k(E_U)\) by (R2).

For \(b\le q+2-\lceil13q/20\rceil\), take \(S_x=F_x\). Applying (R3) gives
\[
 |H_k(x)|\ge kd+k-1-N_k(S_x)-[b>1].
 \tag{R4}
\]
Call all other selected vertices high. They are outside the fixed shortest cycle (on it \(b\le1+m\)), so there are at most \(m\) per selected set. Each sees a common row. For them take \(S_x=E_U\) at both radii and define
\[
 M_k(x)=J_k(E_U)\setminus H_k(x).
\]
Here a crucial reserve comes from the internal ball. Its size minus \(k\) is at least
\[
 \min(q+1-k,b-1)\ge q/3
\]
by the high threshold and \(k\le13q/20\). Therefore (R4) holds with the last indicator replaced by \(|M_k(x)|\) **and an additional \(q/3\) on the right**. Every such missing \(y\) lies in the exact shell \(J_k(E_U)\setminus J_{k-1}(E_U)\), since \(x\) reaches all exits in two steps. In particular for a fixed \(U,y\) there is at most one numerical radius \(k\) of any such occurrence.

### R5. Counting possible charges

Say the slot \((x,U,k)\) is eligible if
\[
 x\notin T_U\cup J_{q-k+1}(E_U).
\]
An actual charge of \(U\) in \(N_k(S_x)\) requires \(U\subseteq J_{k-1}(S_x)\). When \(x\) is outside the selected sets or uses \(F_x\), this is a subset of \(H_{k-1}(x)\). A common row can return to \(x\) in at most \(q-k+1\) steps if \(x\in J_{q-k+1}(E_U)\), which girth forbids. Also \(x\in T_U\) cannot pay for \(U\), by (R2) and its seed choice. For a high root of a different set \(T_V\), the seed \(E_V\) may take **two** steps to reach. This only excludes \(J_{q-k}(E_U)\). Call the actual charges outside eligibility exceptions. Each requires
\[
 x\in T_V\text{ high},\quad
 x\in J_{q-k+1}(E_U)\setminus J_{q-k}(E_U),\quad
 U\subseteq J_{k-1}(E_V).
 \tag{R5}
\]

Count eligible slots for the two radii together. By (R2) and (R3) their total is at most
\[
 \sum_U\{2n-2t_U-(q+2)d+2\}+K(K-1). \tag{R6}
\]
In detail, the discarded balls of the two radii for core \(U\) have lower bounds from (R3) with seed size \(d-1\), at indices \(q-k+1\le66q/100\). If the bound uses a charge for \(V\), then \(V\subseteq J_{q-k}(E_U)\). This and \(U\subseteq J_k(E_V)\) are incompatible by joining the paths between common rows. Self-charges are impossible. Pairing the two directions at complementary indices allows at most two per unordered pair of cores, including at the midpoint.

For example the two lower bounds subtracted for one core have sum at least \((q+2)d-2-N_{a+1}(E_U)-N_{q-a+1}(E_U)\). This explains the two extra steps in (R6).

The right side of (R6) is at most the gain \(\sum_U t_U(q-2)\) in (R4). Indeed
\(qt_U\ge q(d-1)\ge(q-2)d+K+1\) since \(K\le d-1\), and \(n\le qd\).
Let \(H\) be the number of high vertices. Let \(B_a\) count the eligible slots with **no** actual charge, \(D_a\) count the exceptions (R5), and \(M_a\) count all occurrences in the missing sets at both radii. The two indicator costs in (R4) together are at most \(6mK\). Let \(P_a\) be the number of ordered distinct pairs \((x,y)\) for which both \(y\notin H_a(x)\) and \(x\notin H_{q-a}(y)\). Girth gives the exact identity
\(\sum_x(|H_a(x)|+|H_{q-a}(x)|)=n(n-1)-P_a\).
The charge count is exactly the eligible count minus \(B_a\) plus \(D_a\). The preceding bounds therefore give
\[
 n(qd+1-n)+2qH/3+B_a+P_a\le 6mK+M_a+D_a. \tag{R7}
\]

### R6. Payment across radii

Label the two occurrences of a radius by first and second even when they coincide. For a missing \(y\in M_k(x)\), with \(x\in T_U\) high, we have \(y\notin T_U\) by (R2). Classify it as follows.

1. If \(y\) lies outside all selected sets and reaches \(x\) within \(q-k\), reserve it for the argument below using the pair \((y,U)\).
2. If \(y\in T_V\) and \(x\in J_{q-k}(E_V)\), reserve it for the unordered core pair \(\{U,V\}\).
3. In all remaining cases use one unit of \(P_a\). Indeed \(y\) cannot reach \(x\) within \(q-k\), since for a selected \(y\) such a path must leave \(T_V\) through \(E_V\). Use the ordered pair \((x,y)\) for the first radius and \((y,x)\) for the second. A collision could only be a reverse missing occurrence at the complementary radius, which would fall in case 2. Thus this payment is injective.

For a case 1 event, \(y\) reaches some point of \(E_U\) in at most \(q-k+1\) steps via \(x\), because \(x\) has a direct exit. Yet it reaches no common row of \(U\) within \(q-k\), since \(y\in J_k(E_U)\). This prevents a charge of \(U\) from \(S_y=O_y\) at **any** index. Such a charge would require the entire core one layer before the entire exit set. Moreover \(y\) reaches every exit within \(q-k+2\) steps through the high vertex. Hence \(y\notin J_{k-1}(E_U)\) by girth. The slot \((y,U,r)\) is therefore eligible and unused for every paired radius \(r\ge q-k+2\).

For case 2, \(y\in J_k(E_U)\) and \(x\in J_{q-k}(E_V)\). These two balls cannot both contain a common row of the opposite core, by joining the two paths between those rows. So in some direction, say \(U\) to \(V\), \(J_h(E_U)\) meets \(T_V\) at a point \(y'\) but misses **every** common row of \(V\), where \(h=k\) or \(q-k\) according to direction. The same conclusion holds for an exception (R5), with \(h=q-k+1\), since \(J_{k-1}(E_V)\) contains \(U\).

Every common row \(z\) of \(U\) uses \(S_z=E_U\). Its seed reaches \(y'\) by index \(h\), hence some exit of \(V\) by \(h+1\), and no common row of \(V\) by \(h\). Again a charge of \(V\) is impossible at any index. Also \(z\) reaches every exit of \(V\) in at most \(h+3m+1\) steps through \(y'\). Thus \(z\notin J_{q-h-3m}(E_V)\) by girth. All these slots \((z,V,r)\) are eligible and unused for \(r\ge h+3m+1\).

To make this simultaneous, give (R7) weight
\[
 D=\lceil q/70\rceil,\qquad p_a=2^{\lfloor(a-a_0)/D\rfloor}.
\]
Call \(a<a_0+14m\) early. For each group \((y,U)\) of case 1 events at non-early indices take the largest such index \(a_*\). All its events together cost at most \(2m p_{a_*}\), since \(U,y\) determine the numerical shell and at most \(m\) high vertices are available. For each unordered pair of cores group **all** its case 2 events and exceptions at non-early indices. Again take the largest index \(a_*\) in that group. Its total cost is at most \((4md+4m)p_{a_*}\). For case 2 use two directions, at most \(m d\) endpoint choices per direction and one numerical shell per choice, counted at most twice. For (R5) use the same reasoning with at most \(m\) choices per direction.

In each group take the unused slots guaranteed by an event at \(a_*\), at the second radii \(r=q-a'\) for
\[
 a_*-14m\le a'<a_*-4m .
\]
They meet all thresholds above because \(k,q-k\le q-a_*\) and \(h\le q-a_*+1\). The largest required threshold is at most \(q-a_*+3m+2\), and the smallest offered radius is \(q-a_*+4m+1\), sufficient even at \(m=1\). Each has weight at least \(p_{a_*}/2\) since \(14m\le D\). This gives \(5m p_{a_*}\) for case 1 and at least \(5m(q+1-3m)p_{a_*}\) for a core pair, covering their respective costs since \(5m(q+1-3m)-(4md+4m)=m(q+1-19m)>0\). No two groups use the same slot. The first kind uses unselected roots. For the second kind a common root identifies its own core and the charge identifies the other.

Every early index has weight one. For each high vertex the number of missing occurrences across all early indices is at most \(2n\), by the unique shell for each endpoint. The number of exceptions there is at most \(2K\) by (R5), using one numerical shell for each possible charged core. The total early cost is thus at most \(2(n+K)H\). This is where the internal reserve removes a possible logarithmic loss. We have
\[
 a_1-a_0\ge 3q/20-2\ge10D,\qquad
 \frac{q}{3}\sum_a p_a\ge \frac{512qD}{3}
 \ge\frac{512q^2}{210}>2(qd+d)\ge2(n+K).
\]
Indeed the \(D\) indices beginning at \(a_0+9D\) have weight 512. Finally \(6mK\le 6mn/(q+1)< n/2\). Summing (R7) with these weights, the reserve covers the early costs and the unused slots and ordered pairs cover all other events. This contradicts \(n(qd+1-n)\ge n\), proving the theorem. \(\square\)

The constants use only the displayed margins. No finite girth or degree cases are extrapolated into the linear window.

### R7. Finite obstructions behind the counting argument

Here \(b\) counts extra vertices, \(d=q+1+b\), and examples test individual inferences at small orders. The theorem uses no extrapolation from them.

**Zero surplus on the vertices feeding a cycle.** Take a directed \((q+1)\)-cycle \(U\), an independent set \(X\) of size \(b\) and a root \(o\) sending to \(T=U\cup X\). In a separate \(I(qd+1,d)\) let \(E=\{0,\ldots,d-2\}\) and replace the step-one arc of \(qd\) by \(qd\to o\). Each cycle vertex sees its cycle successor and all of \(E\). Each \(X\)-vertex sees \(U\) and the first \(b\) points \(F\) of \(E\). For \(q\ge3\) this is strong and \(d\)-outregular. The replaced step is simulated through the root and \(U\). A return from \(E\) to \(qd\) takes at least \(q\) steps since \(qd-(d-2)>(q-1)d\). All remaining cycles stay in the two components with known girth. We have \(|H_2(o)|=2d-1\).

For \(1\le k\le\lceil q/2\rceil\), \(J_k(E)\) is the interval from 0 through \(kd-2\), by summing jumps before the modified vertex is reached. Thus each cycle vertex has \(|H_k|=kd+k-1\). For a vertex of \(X\), \(J_k(F)\) has size \((k-1)d+b\) and already contains \(J_{k-1}(E)\). Adding \(U\) gives exactly \(kd\). Assigning the cycle gain to every trapped vertex would fail. The replay uses \((q,b)=(7,0),(11,1),(17,3),(23,5)\), of orders \(66,158,380,698\).

**The two missing directions can collide.** For the following four finite certificates use \(I(qd+3d+1,d)\) and two disjoint copies \(o_i,U_i,X_i,E_i\) of the preceding prescriptions, with each ordered exit list \(E_i\) now fresh. Replace the step-one arcs at \(qd+i\) by arcs to \(o_i\), \(i=0,1\). Set \(h_0=\lfloor q/2\rfloor,\ h_1=q-h_0\). One gate in each \(E_i\) begins a path of length \(h_i-1\) to the first point of \(X_{1-i}\), with fresh interiors. Each path row except the endpoint also sees \(0,\ldots,d-2\) in the interval. All nongate exits see \(0,\ldots,d-1\). The gate is last in its list, except that in mode 2 the second gate is first.

| Mode | \((q,b)\) | Order | Distance from first \(X_i\) to first \(X_{1-i}\), in direction order \(0,1\) |
|---|---|---:|---|
| 1 | \((9,1)\) | 182 | \(h_0+1,h_1+1\) |
| 1 | \((10,2)\) | 228 | \(h_0+1,h_1+1\) |
| 2 | \((11,2)\) | 260 | \(h_0+1,h_1\) |
| 2 | \((12,1)\) | 275 | \(h_0+1,h_1\) |

Breadth-first search from every vertex verifies strong connectivity and the absence of an in-neighbor of the start through depth \(q-1\), as well as the displayed distances and both root deficits. From each \(U_i\)-vertex the opposite first \(X\)-vertex is reached at \(h_i\) but no opposite cycle vertex is reached by then. An opposite exit is reached by \(h_i+1\). In mode 1 the two missing occurrences would use the same ordered-pair unit of \(P_a\) under a naive independent count. In mode 2 one direction has no such unit. The early exit in both modes is exactly the obstruction to a later simultaneous layer charge used in R6.

## B2. A closed recurrence for the weighted global bound

**Theorem.** For nonnegative masses \(w\) of positive total \(W\) take the minimum open load \(\delta=\min_{w_i>0}w(O_i)\) on the positive support. For every \(QFree(q)\) graph,
\[
 \begin{array}{ll}
 100q\delta\le127W & (q\ge2),\\
 4q\delta\le5W & (q\ge27),\\
 5q\delta\le6W & (q\ge116),\\
 (q-\sqrt{8q}+10)\delta\le W & (q\ge116).
 \end{array} \tag{G1}
\]
In **each** bound one may replace \(q\delta\) by
\(\min_{w_i>0}(w_i+q w(O_i))\), i.e. replace \(\delta\) by that minimum divided by \(q\). This also gives the corresponding \(qd+1\) numerators at unit weights. The argument uses the supplied triangle bound as an input. It does not require B1 or B3.

Write \(B_q\) for any certified lower bound on \(W/\delta\) when \(\delta>0\). Delete zero-mass vertices. The only imported degree estimate here is
\(200\delta\le69W\) at \(q=3\), from the pinned theorem `ch_q3_69_200`. Its weighted open version follows by taking independent integer clones for rational masses, scaling, then using continuity of finitely many row sums and their minimum. A closed walk in the blowup projects to one of the same length. Set \(B_1=1\).

### G2. Three rules

Fix \(q\ge2\), a candidate \(B>1\), and \(a=1-1/B\). Each of the following is sufficient for \(B_q=B\).
\[
\begin{array}{ll}
\mathrm{I}& a^{\lfloor q/2\rfloor}+a^{\lceil q/2\rceil}\le1,\\
\mathrm{II}& q\ge3,\quad
 a^{\lfloor q/3\rfloor}\begin{cases}(1+a)/2&q\equiv2\pmod3,\\1&\text{otherwise}\end{cases}
 \le131/200,\\
\mathrm{III}& B a^t\le B_{q-t-1}\quad\text{for some }1\le t\le q-2.
\end{array} \tag{G2}
\]
For a proof suppose \(W<B\delta\) and minimize the order of such a graph at this fixed \(q,B\). Put \(H_j(i)\) equal to the vertices reached from \(i\) in 1 through \(j\) steps. For \(j<q\) there is no arc from this set to \(i\). The nonempty set for \(j\ge1\) is proper, so some row there has internal load at most \(w(H_j(i))/B\) by minimality. Its other successors are in the next layer. Starting with \(w(H_1(i))\ge\delta\), we obtain
\[
 w(H_{j+1}(i))\ge \delta+a w(H_j(i))\quad(1\le j<q),\qquad
 w(H_j(i))\ge B\delta(1-a^j)>W(1-a^j)\quad(1\le j\le q).
 \tag{G3}
\]
Rule I follows by summing both radius bounds with multipliers \(w_i\). Reachability within the first radius and reverse reachability within the complementary radius are disjoint on ordered pairs, so the sum is at most \(W^2-\sum w_i^2\).

For II put \(k=\lfloor q/3\rfloor\). Positive distance at most \(k\) defines a \(QFree(3)\) relation by concatenation. When \(q=3k+2\), use two labels per vertex with masses \(w_i/2\), allowing arcs to vertices at positive distance at most \(k\) for equal labels and \(k+1\) for unequal labels. A closed walk of length at most three changes labels at most twice, so it would give a forbidden closed walk of length at most \(3k+2\). The open load on each copy is the average of the two consecutive ball masses. Thus (G3) and II give a strict violation of the imported bound in either construction.

For III, double counting (G3) with weights \(w_i w_j\) shows that some punctured inward ball of radius \(t\) has mass greater than \(W(1-a^t)\). Delete its union with the center \(u\). Each survivor formerly sending into the deleted set is given all of \(O_u\) as successors, retaining old arcs among survivors. These targets survive since \(t+1\le q\), and are nonempty of mass at least \(\delta\). An inserted loop would close an old walk of length at most \(t+2\le q\). If a new short cycle uses an inserted arc, take the segment of old arcs from the head of one inserted arc to the tail of the cyclically next one. In a cycle of length \(l\) this segment has length at most \(l-1\). Close it via one old arc to the deleted set, at most \(t\) steps to \(u\), and one arc from \(u\) to the segment start. Thus \(l\le q-t-1\) is impossible, even with several insertions. So the remaining mass is at least \(B_{q-t-1}\delta\), and is strictly less than \(Wa^t<B\delta a^t\), giving III.

### G3. Rational certificate and infinite tail

The following finite certificate specifies its witnesses algorithmically. Start with \(k_1=1000\). In order for \(2\le q\le126\), let \(k_q\) be the greatest integer from 1000 through \(1000q\) passing one of (G2), with \(B=k_q/1000\) and all previous bounds \(B_i=k_i/1000\). At 1000 use the trivial bound as fallback. Each test is monotone in the candidate, hence binary search suffices. The replay rechecks every chosen witness directly with integer powers. Equivalently, for a candidate \(k>1000\) and \(u=k-1000\), the contraction test is \(u^t\le k_{q-t-1} k^{t-1}\). Its finite results are
\[
 \max_{2\le q\le126}\frac{1000q}{k_q}=\frac{10000}{7879}<\frac{127}{100}
 \quad(q=10),\qquad k_{116}=96677.
\]
The last indices exceeding \(5/4,6/5\) are respectively 26 and 115. The replay uses rules I, II and III respectively 4, 14 and 107 times, taking the first accepted rule and the least acceptable contraction radius. The script gives the full executable finite proof. For \(q\ge127\) use rule III with \(t=10,\ B=5q/6\). The bound
\[
 (1-6/(5q))^{10}\le 1-12/q+324/(5q^2)\le1-11/q
\]
follows by the quadratic Taylor bound with nonpositive third derivative and \(q\ge65\). This closes induction from 116.

For the last row of (G1) put \(D(q)=q-\sqrt{8q}+10\). On \(116\le q\le133\), \(5q/6\ge D(q)\) by squaring. For \(q\ge134\), write \(k=\sqrt{2q},\ t=\lfloor k\rfloor,\ h=t+1\). Then \(q-h\ge116\), since \(q-\sqrt{2q}-1\) is increasing here. Taylor's inequality gives
\[
 D(q)(1-1/D(q))^t\le D(q)-t+\frac{t(t-1)}{2D(q)}.
\]
Also \(D(q-h)-D(q)\ge-h+2h/k+h^2/k^3\), by
\(1-\sqrt{1-u}\ge u/2+u^2/8\) on \([0,1]\) (differentiate twice). Hence III follows if
\[
 2(t+1)/k+(t+1)^2/k^3-1-\frac{t(t-1)}{k^2-4k+20}\ge0.
\]
This is concave in \(t\), since \(k^3>k^2-4k+20>0\). Its values at \(k-1,k\) are
\[
 \frac{14k+20}{k(k^2-4k+20)},\qquad
 \frac{10k^3+53k^2+36k+20}{k^3(k^2-4k+20)},
\]
both positive. This proves the analytic tail.

Finally for the asserted closed-load upgrade replace each positive vertex by \(I(qr+1,r)\), with complete prescribed cross-arcs and uniform mass \(w_i/(qr+1)\) within its fiber. Internal jumps exclude short returns, and a closed walk leaving a fiber projects after deletion of internal steps. Each row has open load \(w(O_i)+r w_i/(qr+1)\). Apply the open bound and let \(r\to\infty\), using finiteness of the minimum. \(\square\)

## B3. Variable cycle prices and weighted distance balls

The two vertex functions in this section play different roles. The mass \(w_v\) contributes to a parent's open out-load. The toll \(p_v\) contributes to the length of a walk. We assume a finite nonempty loopless digraph and use positive masses, writing \(w(X)=\sum_{v\in X}w_v\) and \(\delta=\min_v w(O_v)\). For nonnegative masses of positive total, restrict to their positive support and take the minimum there. This preserves the relevant loads and every cycle lower bound. Tolls can vanish. Charge a closed walk once per step at its tail, including multiplicities. A lower bound on every simple directed cycle then holds on every positive-length closed walk by decomposition and nonnegativity.

### P1. A finite integral with variable residence times

Suppose every cycle has toll at least \(G>0\). For \(i\ne j\) let \(c_{ij}\) be the minimum **internal** vertex toll on a path from \(i\) to \(j\), with value \(+\infty\) if unreachable. In particular an arc has internal toll zero. We can take simple paths by removing repeated subwalks. Concatenating opposite paths gives
\[
 c_{ij}+c_{ji}\ge G-p_i-p_j.
 \tag{P1}
\]
Fix a root \(i\) and horizon \(T\ge0\) with \(p_i+T<G\). At \(0\le t\le T\), use the two sets
\[
 I(t)=\{j\ne i:c_{ij}+p_j\le t\},\qquad
 B(t)=\{j\ne i:c_{ij}\le t<c_{ij}+p_j\}.
\]
Every out-neighbor of \(I(t)\) is in \(I(t)\cup B(t)\). Indeed an arc back to \(i\) gives a closed walk of cost at most \(p_i+t\), and extending a minimizing path to any other neighbor gives internal toll at most \(t\). If \(I(t)\) is empty, all out-neighbors of \(i\) are in \(B(t)\). Thus whenever each nonempty \(I(t)\) has induced minimum load at most \(\sum_{j\in I(t)}w_j f_j\), for numbers \(0\le f_j\le1\), we have
\[
 \delta\le w(B(t))+\sum_{j\in I(t)}w_j f_j.
\]
Multiply by \(\mu e^{\mu t}\), with \(\mu>0\), and integrate. This means summing the antiderivative differences on the finite partition given by endpoints \(c_{ij},c_{ij}+p_j\) in the integration interval. With \(E=e^{\mu T}\), we obtain
\[
 (E-1)\delta\le\sum_{j\ne i} w_j E U_{p_j,f_j}(T-c_{ij}),\qquad
 U_{b,f}(r)=
 \begin{cases}
 0 & r\le0,\\
 1-e^{-\mu r}&0\le r\le b,\\
 f+(1-e^{-\mu b}-f)e^{-\mu(r-b)}&r\ge b.
 \end{cases}
 \tag{P2}
\]
An unreachable vertex contributes zero. The middle formula integrates the boundary alone. The last formula adds the integral over the part after the vertex enters \(I(t)\). In particular \(U_{b,f}(r)\le1-e^{-\mu r}\le\mu r\) for \(r\ge0\), since both rates are at most one. If \(f\le1-e^{-\mu b}\), the last formula is at most \(1-e^{-\mu b}\).

### P2. A weighted price-variance bound

**Theorem.** Suppose \(0\le z_i\le1\) and every cycle satisfies \(\sum_{i\in C} z_i\ge2\). Set
\[
 F(a)=a(4+a)/5,\qquad K(a)=(1-a)(1+a/2),\qquad E(a)=1+K(a).
\]
Then
\[
 \boxed{\quad \delta\le Y:=\sum_i w_i F(z_i)
      =\sum_i w_i z_i-\tfrac15\sum_i w_i z_i(1-z_i).\quad}
 \tag{P3}
\]
In fact with \(Z=\sum_i w_i F(z_i)K(z_i)\) we have
\[
 (Y-\delta) Z\ge \sum_i w_i^2 F(z_i)^2 K(z_i).
 \tag{P4}
\]
For unit masses the variance coefficient in (P3) is twenty times the \(1/100\) in `CyclePacking.ai_yi_quantitative_price_inequality_sharp`. The new assertion concerns arbitrary prices. Uniform prices alone in (P3) give a weaker multiplicative bound than B2.

**Proof.** First take strictly positive prices. We induct on the number of vertices. The one-vertex assertion follows from \(\delta=0\). When all prices are one, (P3) follows from \(\delta\le w(V)\), and (P4) vanishes on both sides. Otherwise \(Z>0\). Apply (P2) with \(p=z\), \(G=2\), \(\mu=4/5\), \(f_j=F(z_j)\), and root-dependent
\[
 T_i=\log E(z_i)/\mu<1.
\]
Here \(E\le2<e^{4/5}\), the latter inequality following already from the quadratic Taylor lower bound. The inductive hypothesis applies to every nonempty \(I(t)\) since it excludes the root. Let \(P_{ij}=E(z_i)U_{z_j,F(z_j)}(T_i-c_{ij})\). We claim
\[
 F(a)P_{ij}+F(b)P_{ji}
 \le F(a)F(b)(K(a)+K(b)),\qquad a=z_i,\quad b=z_j.
 \tag{P5}
\]
After proving this, multiply (P2) by \(w_i F(z_i)\), sum over \(i\), and group the two directed terms of each unordered pair. By (P5) the right side is at most \(YZ-\sum_i w_i^2 F(z_i)^2 K(z_i)\), exactly (P4). This implies (P3) and closes induction. Finally replace each zero price by \(\epsilon\in(0,1]\) and take the limit in both polynomial inequalities. This also handles \(Z=0\) with mixed zero and unit prices.

**Proof of the pair claim.** Abbreviate \(E_a=E(a)\), and similarly for \(F,K\). Put \(r=T_i-c_{ij}\) and \(s=T_j-c_{ji}\). When at most one is positive we may assume \(s\le0\). If \(r\le0\) there is nothing to prove. For \(r>0\), the two positive branches of (P2) give
\[
 P_{ij}-K_aF_b
 =F_b+e^{\mu c_{ij}}\big((1-F_b)e^{\mu\min(r,b)}-1\big)
 \le (1-F_b)(e^{\mu b}-1)\le K_b F_b.
\]
The bracket is nonpositive since \(1-e^{-\mu b}\le\mu b\le F_b\). For the last inequality, \(e^{4/5}<223/100\) follows by summing through degree three and bounding the remaining series by its first term times \(1/(1-\mu/5)\). The margin is \(137/31500\). Thus \(e^{\mu b}-1\le (4/5)b+(43/100)b^2\) by bounding \(b^j\le b^2\) for \(j\ge2\). Use \(1-F_b=(1-b)(5+b)/5\) and
\[
 (4+b)(1+b/2)-(5+b)(4/5+43b/100)=b/20+7b^2/100.
\]
This proves (P5) when one term vanishes.

Now take \(r,s>0\) and write \(L(x)=\log E(x)-\mu(1-x)\). By (P1), \(\mu(r+s)\le L(a)+L(b)\). Using the bound \(U\le\mu r\) and its counterpart for \(s\), it suffices to prove
\[
 E_a(L(a)+L(b))\le F_b(K_a+K_b)
 \quad(0\le a,b\le1).
 \tag{P6}
\]
Indeed, \(P_{ij}/F_b+P_{ji}/F_a\) is at most \(\mu(r+s)\max(E_a/F_b,E_b/F_a)\), and (P6) works in both orders.

For \(b\le7/10\), apply the tangent inequality for \(\log\) at \(E(2/3)=13/9\) and then at \(E(0)=2\). This gives
\[
 \begin{aligned}
 L(a)&\le \log(13/9)-4/15-(a-2/3)/130-9(a-2/3)^2/26\\
 &\le \log(13/9)-4/15+1/23400,\\
 L(b)&\le \log 2-4/5+11b/20-b^2/4.
 \end{aligned}
\]
The scalar constant in the sum is negative, since for \(x=16/15-1/23400\) the sum \(\sum_{j=0}^4 x^j/j!\) exceeds \(26/9\). Also
\[
 F_b K_b-11b/20+b^2/4=b(1/4+b/20)(1-2b^2)\ge0.
\]
Consequently \(L(a)+L(b)\le F_b K_b\), and \(E_a K_b\le K_a+K_b\) proves (P6).

For \(b\ge7/10\), use \(\log(1+t)\le t(2+t)/(2+2t)\) for \(t\ge0\). The right side minus the left vanishes at zero and has derivative \(t^2/(2(1+t)^2)\). As \(1-x\ge2K_x/3\),
\[
 E_x L(x)\le (7/15)K_x-K_x^2/30.
\]
In particular \(L(b)\le (7/15)K_b\), so
\[
 E_a(L(a)+L(b))\le(7/15)((1+K_b)K_a+K_b).
\]
Since \(F\) is increasing and \(E\) decreasing, \(F_b\ge329/500>1967/3000\ge(7/15)E_b\). This proves (P6), finishing the pair claim and the theorem. \(\square\)

### P3. An exact obstruction to a girth-only improvement in ordinary fractional packing

For any integers \(r\ge1\) and \(L\ge2\), take \(r+1\) vertices \(h_0,\ldots,h_r\). For each \(i\) add \(L-1\) private independent layers \(U_{i,j}\) of \(r\) vertices. Use exactly the complete joins
\[
 h_i\longrightarrow U_{i,1}\longrightarrow\cdots
 \longrightarrow U_{i,L-1}\longrightarrow\{h_k:k\ne i\}.
\]
This is a strongly connected \(r\)-outregular graph. All paths leaving a high vertex \(h_i\) next encounter a different high vertex after exactly \(L\) steps. Every cycle uses at least two high vertices, and a round trip between two distinct high vertices has length \(2L\). Hence the girth is \(2L\), which can exceed any specified \(q\).

With capacity one per vertex, a fractional cycle packing assigns nonnegative weights to cycles so that the weight through each vertex is at most one. Its total is at most \((r+1)/2\), by adding capacities at the high vertices. For each unordered pair of high vertices select the round trip using the first vertex in each relevant layer and assign it weight \(1/r\). Every high vertex and every selected layer vertex is used with total weight one, so the bound is attained. The price vector equal to one on the high vertices and zero elsewhere has total \(r+1\) and zero variance. This realizes the obstruction for arbitrarily large girth. A multiplicative improvement to the ordinary \((r+1)/2\) packing floor cannot follow from a girth hypothesis alone.

### P4. A weighted shortest-cycle bound for two independent vertex functions

**Theorem.** Let \(0\le\lambda_i\le1\) and let every directed cycle have total \(\lambda\)-toll at least \(g>0\). Write \(S(X)=\sum_{i\in X}w_i\lambda_i\) and \(S=S(V)\). Then
\[
 \boxed{\qquad S\ge (g-4\sqrt g)\delta.\qquad}
 \tag{P7}
\]
In particular for \(\delta>0\) and unit tolls the ordinary girth is at most
\(w(V)/\delta+4\sqrt{w(V)/\delta+4}+8\), by solving the quadratic in \(\sqrt g\). For prices \(z_i\in[0,\eta]\), \(\eta>0\), with cycle sums at least two, applying (P7) at \(\lambda=z/\eta\) and \(g=2/\eta\) gives
\[
 \sum_i w_i z_i\ge(2-4\sqrt{2\eta})\delta.
\]
The leading coefficient two is sharp on directed cycles of length \(m\), with unit masses and constant price \(2/m\), as \(m\) tends to infinity.

**Proof.** Induct on order simultaneously for all \(g\). We may assume \(\delta>0\), so a cycle exists and \(S>0\). Put \(x=\sqrt g\). The case \(x\le4\) is immediate. For \(4<x\le21/2\), apply (P3) with \(z_i=2\lambda_i/g\) to obtain
\[
 \delta\le(8/5+4/(5x^2))S/g.
\]
The product \((1-4/x)(8/5+4/(5x^2))\) is increasing for \(x\ge4\) since its derivative is \((32x^2-8x+48)/(5x^4)\), and at \(21/2\) it is \(1-233/46305\). This proves the base range.

For \(x>21/2\) put
\[
 D=g-4x,\qquad \mu=1/(D-1),\qquad d=5x/4.
\]
Here \(D>1\) and \(d+3<g\). Use (P2) with \(p=\lambda\), \(G=g\), \(T=d\), \(f_j=\lambda_j/D\). The order induction applies to every nonempty \(I(t)\) at the same threshold \(g\). Since
\[
 1-e^{-\mu b}\ge\frac{\mu b}{1+\mu b}
 =\frac{b}{D-1+b}\ge b/D\qquad(0\le b\le1),
\]
each normalized contribution in (P2) is at most \(\mu h_{ij}\) where
\(h_{ij}=\min(\lambda_j,(d-c_{ij})_+)\), interpreted as zero if unreachable. Dividing by \(\mu e^{\mu d}\) now gives
\[
 \sum_{j\ne i} w_j h_{ij}\ge \frac{1-e^{-\mu d}}{\mu}\delta
 \ge(d-\mu d^2/2)\delta.
 \tag{P8}
\]
The final inequality follows by integrating \(e^{-y}\ge1-y\).

Choose a root \(u\) with probability \(w_u\lambda_u/S\) and independently choose \(L\) uniformly in \([d+1,d+2]\). Form
\[
 A=\{u\}\cup\{a\ne u:\lambda_a+c_{au}+\lambda_u\le L\}.
\]
The continuous average can equally be evaluated by partitioning the interval at the finitely many thresholds defining \(A\). For each ordered pair \(i\ne j\),
\[
 \lambda_j\Pr_L[\lambda_i+c_{ij}+\lambda_j\le L]\ge h_{ij}.
\]
Indeed when \(h=h_{ij}>0\), the threshold is at most \(d+1+\lambda_j-h\). The probability is at least \(1-\lambda_j+h\), and \(\lambda_j(1-\lambda_j+h)-h=(1-\lambda_j)(\lambda_j-h)\ge0\). Multiplying this pair bound by \(w_i\lambda_i w_j/S\) and summing, (P8) gives
\[
 \mathbb E S(A)\ge (d-\mu d^2/2)\delta.
 \tag{P9}
\]

Delete \(A\). For each remaining vertex \(v\) with an old arc to \(A\), insert arcs to all of \(O_u\), retaining old arcs among the survivors. The set \(O_u\) is disjoint from \(A\), since an arc from \(u\) to a member of \(A\) would close a walk costing at most \(L<g\). It is nonempty and has mass at least \(\delta\), so the remaining graph is nonempty and the load floor is preserved. An added loop at \(v\) would give \(u\to v\to a\leadsto u\) with \(a\in A\), of cost at most \(L+1<g\). For \(a=u\) use the length-zero path to \(u\).

Every cycle after deletion has toll at least \(g-L\). A cycle using no inserted arc already has toll at least \(g\). Otherwise retain the old-arc segment from the head \(y\) of an inserted arc to the tail \(v\) of the next inserted arc in cyclic order. This includes both endpoints and can consist of a single vertex. With just one inserted arc, take the rest of the cycle. We have \(u\to y\) and \(v\to a\) for some \(a\in A\). Close the segment in the original graph using \(v\to a\leadsto u\to y\). The extra vertex toll is at most \(L\) by definition of \(A\), and the segment's toll is at most the new cycle's toll. This proves the claim.

Apply order induction to the remaining graph at the positive threshold \(g-L\). Its coefficient \(g-L-4\sqrt{g-L}\) is positive since \(g-d-2>16\). By the tangent inequality for square root,
\[
 S-S(A)\ge(g-L-4\sqrt{g-L})\delta
           \ge (D-L+2L/x)\delta.
\]
Average this bound and add (P9). As \(\mathbb E L=d+3/2\), the excess coefficient over \(D\) is
\[
 d-\mu d^2/2-(d+3/2)(1-2/x)
 =1+3/x-\frac{25x^2}{32(x^2-4x-1)}\ge0.
\]
After clearing denominators the numerator is \(7x^3-32x^2-416x-96\). Dividing it by \(x^2\) gives an increasing function on \(x>0\), equal to \(99/98\) at \(21/2\). This proves (P7). \(\square\)

## Lean 4.35.0 blueprint and verification boundary

The following order keeps the numerical CH input out of the general engines. Paths and declarations in backticks exist in the supplied tree. Suggested new module names are marked as proposals.

1. **Stationary operators in Core.** Extend `DATG/Core/StationaryQuadratic.lean` and `DATG/Core/InhomogeneousSchur.lean` through a proposed `DATG/Core/StationaryReset.lean`. Use `loadMatrix`, `secondMarkov`, `weightBiasedMarkov`, `dualProb`, `stationaryQuad`, `powerScore`, `schurTraceChain` and `schurReward`. Specialize `schurReward_stationary_conservation` and `exists_kac_poisson_potential` at reward \(1-h\) for (C2). Prove (C1) by finite sums. Treat (A1) first as a polynomial identity for rows satisfying the two resolvent equations. Prove the zero-sum norm inequality by splitting into positive and negative parts. Then package (A2) and (A4)–(A5) with positive denominators.
2. **Stationary concentration and CH application.** Separate the base lemma with two coefficients \(\lambda,\lambda'\) satisfying (A5) from the internal reset argument. Use `qStep_stationary_prob_le_inv_succ`, the walk construction in `qStep_stationary_concentration`, and the convex chord in (A8). The old one-coefficient theorem alone does not justify changing the diagonal. Express a composition on a dependent sum of fiber types. In proposed `DATG/Targets/CH/IrregularFibers.lean` combine the lemma with `weighted_triangleFree_edge_sum_le_quarter`, `one_le_sigma_mul_stationaryQuad`, `exponent_two_directed_edge_identity`, `exponent_two_nonedge_sos` and `quadratic_le_one_implies_monotone_tilts_and_power_window`. Use `DATG/Targets/CH/ConnectivityAndStationary.lean` declarations `shortcutFree_hereditary_weighted_ch` and `subBlowup_hereditary_weighted_ch` for the independent weighted conclusion. For the stationary reduction use `SignedSupport.IsMinimalPosSupport` and `ch_minimal_failure_properties` in `DATG/Targets/CH/SignedInverseAndStability.lean`, which also defines `WeightedCH` and `HereditaryWeightedCH`.
3. **Global recurrence.** In a proposed Core module on ball growth prove (G3) as a strong induction on order, at fixed real \(B\). Use `DATG/Core/LayeredGirth.lean` with `wSet`, `wOutDeg`, `totalWeight`, `weighted_punctured_outBall_inBall_duality`, `outBall_inter_inBall_eq_singleton` and `weighted_inBall_contraction_step` for I and III. Prove the two-label distance relation on \(V\times\mathrm{Fin}\,2\) in Core with a generic triangle bound as parameter. In proposed `DATG/Targets/CH/GlobalRecurrence.lean` use `qFree_iff_galoisResidual_qFree` and `DATG/Targets/CH/FlagSOSCerts.lean` theorem `ch_q3_69_200` for II. Use the replay to generate 125 triples of numerator, rule and radius. Only acceptance and the target ratios need kernel checking, so no binary search or optimality assertion is required in Lean. Clear denominators in naturals, then prove the Taylor inequalities and the two endpoint polynomial identities. Finish with the interval-fiber limit.
4. **Records and cancellation.** Reuse `DATG/Core/BackwardSeparator.lean` declarations `seedBall`, `mem_seedBall_succ`, `seedBall_mono_radius`, `seedBall_outN_eq_puncturedOutBall`. In proposed `DATG/Core/LayerRecords.lean` use integer deficits, implement the greedy hitting lemma by finite averaging, and formalize the distance-decreasing forest and R2–R4 before counting slots. The existing `DATG/Core/RepairSampling.lean` is context for the repair. The proof here uses deterministic hitting. Supply the lower-mass oracle directly from `weighted_slope_one_qFree_bound` to avoid a Core dependency on the target recurrence. Keep an explicit witness for each chosen trapped set and common subset. Use a two-element radius label even at the midpoint. Prove the case 3 injection first, then group the two other event types by their keys using finite fibers and a maximum index. Formalize the dyadic weight with natural division and powers of two. In proposed `DATG/Targets/CH/LinearWindow.lean` thin rows by choosing subsets of cardinality \(d\), apply (R7) and sum. Use `DATG/Targets/CH/UpperHalfPlane.lean` theorem `ch_upper_half_plane_all` below the window. The small-core condition in `DATG/Core/LightCycleCharge.lean` definition `IsLightCycle` is unnecessary here.
5. **Variable prices in Core.** Extend the interfaces of `DATG/Core/CyclePacking.lean` for `IsDirectedCycle`, `IsFeasibleCyclePrice`, `closedWalk_price_ge_two` and `IsFracCyclePacking` with a real threshold. In proposed `DATG/Core/VariablePriceBalls.lean` minimize internal toll over simple paths, represent missing paths by an option, and prove (P1)–(P2) using finite sums of exponential endpoint differences. Then prove (P5)–(P6), order induction, and the zero-price limit. For (P7) use strong induction on order generalized over \(g\), taking finite interval averages at the finitely many deletion thresholds. Instantiate the uniform and small-price conclusions in the CH target. This branch is independent of the other proofs.

### Reproduction

Run from the checkout with assertions enabled.

```sh
python3 -u -B -W error tools/audit_zero_float.py studies/targets/ch/astra130_global_ch_non_treadmill_strike/verify_astra130.py
```

The script contains no imported study data or solver dependency. It constructs the graphs, solves the load and balance equations, checks (A0) on the positive sample, verifies the reset identity on the eight-vertex example and (C1)–(C2) on every nonempty proper cut of that composition, the five-cycle and the three-vertex extension of \(I(7,2)\) from A5. It replays both radius constructions, every finite recurrence step, the rational endpoints of the analytic bounds, and the price and packing certificates. Polynomial checks by evaluation use more distinct arguments per variable than the degree after clearing denominators. Inequalities over continua, structural inductions and the supplied Lean inputs are justified by the proofs or named source theorems. The replay is not a kernel verification of the new theorems.
