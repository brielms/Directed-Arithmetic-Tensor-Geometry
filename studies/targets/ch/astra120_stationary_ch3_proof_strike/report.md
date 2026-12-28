# Astra 120 · Stationary closure for directed triangles

**Directed Arithmetic Tensor Geometry (DATG)** · [Exact replay](verify_astra120.py)

**Verdict. Unrestricted CH(3) and the one-sided and two-sided stationary conjectures remain open in this study.** The entire negative region for the exact two-block load law is excluded for **biregular** blocks, with no group hypothesis. The proof gives more than the requested sign. In that class,
\[
   2J_t\le(\sigma-1)\Lambda,\qquad
   \mathcal S^{(\beta)}\ge0\quad(0\le\beta\le2),
   \qquad \Lambda=\sum_i\pi_i/s_i .
\]
The first bound fails already for three biregular blocks. A second proposed strengthening, replacing nonneighbors by exact second neighbors, fails in both directions at **minimum order nine**. Neither failure refutes stationary closure.

| Result | Scope |
|---|---|
| Product constraint from weighted SNC and the exact two-block load polynomial | Excludes Neon's tuple and every exact negative \(Q_2\) on regular blocks, including atomless limits |
| A cut and diameter refinement | Proves the factor two above. A sequence of biregular bipartite examples approaches equality |
| A stationary quadratic form \(C=m^\top M m\) | \(C\le1\) suffices simultaneously for every power in \([0,2]\). At 2 there is an exact sum of squares on nonedges |
| Four-step concentration and a weighted triangle-free bound | Prove the entire power window over shortcut-free bases with regular fibers of admissible load, even with internal shortcuts |
| Three-block obstruction | The block SNC tests in both directions on every principal subset can coexist algebraically with a strictly positive inverse and \(\sigma<1\). No graph realization is claimed |
| Exact failures | Nine vertices for stationary second neighborhoods, 6,040 vertices for the half-ratio bound, and a simpler infinite three-block family for the latter |

The arguments below are mathematical proofs except where a finite computation is identified. The order-nine minimality claim uses an exhaustive computer check. No Lean was run. I use [Astra 119, §4](../astra119_wave_f_ch_strike/report.md), [Neon 46](../neon46_stationary_closure_killtest/report.md), and the real-weighted SNC theorem `exists_real_weighted_secondOutN_ge_outN` in [GaloisResidual](../../../../DATG/Core/GaloisResidual.lean). For the underlying finite SNC result see also [Bourneuf, Charbit, Coulomb and Thomassé](https://arxiv.org/abs/2611.32872). No general CH bound is assumed.

## 1. Two blocks without group structure

### 1.1 Conventions and the global constraint

All graphs are finite, loopless and oriented, with no directed triangle. For stationary statements use a nontrivial strongly connected graph with \(Mx=\mathbf1,\ M=I+3A,\ x>0\). Write \(\sigma=\mathbf1^\top x,\ s=Ax,\ t=A^\top x,\ R=J-I-A-A^\top\), with \(J\) the all-ones matrix. Thus \(r=Rx\) gives nonneighbor mass. The exact second out-neighborhood \(T_i\) consists of endpoints at directed distance exactly two. It lies in \(R_i\). The only combinatorial input for the basic two-block theorem is
\[
    \forall w\ge0\quad \exists i\quad [(R-A)w]_i\ge0 .                 \tag{1}
\]
Indeed weighted SNC gives \(w(T_i)\ge w(O_i)\). Use (1) on induced graphs as well.

A partition is biregular here when every ordered block has constant row sums and constant column sums, with the appropriate normalization for unequal sizes. Put
\[
 a=1-(1+3d_{00})/n_0,\quad b=1-(1+3d_{11})/n_1,\quad
 p=d_{01}/n_1,\quad q=d_{10}/n_0,\quad e=1-p-q.
\]
Here \(q\) is a cross density throughout §1. We have \(p,q>0,\ e\ge0\). Since \(M\) is invertible modulo 3 and preserves the space of block constants, its real inverse does too. Here \(d_{ij}\) counts outgoing neighbors in block \(j\) from one vertex of block \(i\), and \(n_i\) denotes the block order. Let \(X,Y\) be the total loads in the two classes. The equations are
\[
 (1-a)X+3pY=1,\qquad 3qX+(1-b)Y=1.                              \tag{2}
\]
When \(w\) is uniform separately with block masses \(U,V\), the two **row values** of \((R-A)w\) are
\[
 aU-uV,\quad bV-vU,\qquad u=2p+q-1,\quad v=p+2q-1.
\]
Applying (1) internally yields \(a,b\ge0\). Applying it across the two parts gives
\[
                    \boxed{ab\ge u_+v_+.}                         \tag{3}
\]
If \(u,v>0\) and \(ab<uv\), choose \(U/V\) strictly between \(b/v\) and \(u/a\), with infinite upper endpoint if \(a=0\). Both rows would be negative. This couples the two internal slacks, even though the tests inside individual cross neighborhoods can miss the obstruction.

At Neon's point \((a,b,p,q)=(1/5,1/5,9/25,12/25)\) the gap \(uv-ab=3/125\). The simple weights \(U=4,V=5\) already make both rows negative. The formal loads \(175/572,100/143\) and formal value \(-81/81796\) are correct. They cannot arise from such a graph.

**Scope of the density statement.** Four global averages alone do allow that tuple. On two atomless blocks with independent uniform coordinates orient only in increasing coordinate order, with conditional arc probabilities \(8/15\) internally, \(18/25\) from 0 to 1 and \(24/25\) from 1 to 0. The averages are exactly the specified ones, with \(a=1-3p_{00}\) and similarly for \(b\). In fact this realizes any internal averages at most \(1/2\) and, by varying the interleaving of the orders, any cross averages with \(p+q\le1\). Put a fraction \(\theta\in[p,1-q]\) of block 0 before all of block 1 and the rest after, thinning the two directions to the desired densities. These are acyclic examples. They have no two-state stationary interpretation. With only outgoing equitability, incoming row values need not be constant either. The theorem concerns the regular quotient for which the stated \(Q_2\) is the stationary numerator.

**Digraphons.** Use normalized probability measure within each part, an oriented kernel \(W\) with \(W(x,y)+W(y,x)\le1\), zero directed triangle density, and constant row and column integrals on each rectangle. Use \(a=1-3p_{00}, b=1-3p_{11}\), no singleton term. We assert the theorem for positive block-constant solutions of (2) and the block-uniform stationary law. We do not assume a general integral operator is invertible or uniquely ergodic. The same conclusions apply if uniqueness forces these laws.

Here is a transfer argument used also in §1.3. Independently sample \(N\) points per part. For each unordered pair independently conditionally choose one orientation or neither using the kernel probabilities. Almost surely no short cycle occurs, by the orientation rule and zero triangle integral. Given a single sampled point, its incident indicators to the other sampled points in a fixed part in a fixed direction are independent bounded variables of the required mean. Their centered sum has fourth moment \(O(N^2)\) by expansion, since singleton indices vanish. A union bound over all rows, columns and blocks gives uniform normalized errors \(o(1)\) along a choice of samples, for instance with tolerance \(N^{-1/8}\). The omitted diagonal costs \(O(1/N)\). Strict violations of the internal sign or (3) would persist on every relevant row for fixed test masses. This proves the claimed limit constraints. No approximation of stationary distributions is needed.

### 1.2 The whole negative region disappears

Relabel to have \(p\ge q\). Put
\[
 \tau=Y/X,\quad D=(\sigma-1)/X,\quad
 H=q+p\tau,\quad K=q^2+p^2\tau,\quad Z=(p-q)^2\tau .
\]
Then
\[
 a=D+(3p-1)\tau,\qquad b\tau=D+3q-1,\qquad
 (1+\tau)K=H^2+Z.                                                \tag{4}
\]
Normalize \(\nu_i=\pi_i/s_i\) to a probability \(m=\nu/\Lambda\). The two masses of \(m\) are \(q/H,p\tau/H\), by balance across the cut. Uniformity within parts follows by substituting in stationarity using the column sums. In particular, writing \(s_0,s_1\) for the per-vertex outgoing masses, the numerator in Neon's normalization is
\[
 Q_2=(qX s_0+pY s_1)\mathcal S
 =qaX^2+pbY^2+[(p+q)(1-p-q)-2pq]XY .
\]
This follows by multiplying the two row values above by \(qX,pY\) and adding. Using (2) gives
\[
 J_t/\Lambda=m^\top(t-s)=XZ/H,\qquad
 Q_2=X^2(HD-Z),\qquad
 C:=\sum_i m_i^2/x_i=K/(XH^2).
\]
In the atomless statement the last sum is the density integral. By (4), \(C\le1\) is equivalent to \(D\ge Z/K\).

If \(u\le0\), then \(D\ge1-3q\ge2(p-q)\), which dominates \(2Z/H\) as \(H\ge p\tau\). Also \(C\le1\), since \(p+q\le2/3\) and
\[
 1-C=a m_0^2+b m_1^2+(2-3p-3q)m_0m_1                         \tag{5}
\]
where \(m_0,m_1\) here are block masses. This follows from \(C=m^\top M m\), proved in §2, or direct substitution.

Otherwise (3) gives \(ab\ge uv\) and hence
\[
 F(D):=D^2+(3H-1-\tau)D-2Z=\tau(ab-uv)\ge0 .                   \tag{6}
\]
If \(p=q\), internal nonnegativity and (3) give \(D\ge0\). Indeed a negative \(D\) would require \(3p-1>0\) and \(ab<(3p-1)^2\). Then \(Z=0\) and \(C\le1\). If \(p>q\), a negative \(D\) would require both \(3p-1,3q-1>0\) and \(ab<(3p-1)(3q-1)=uv-2(p-q)^2\). Thus \(D\) is at least the positive root. Now
\[
 \frac{H^2}{Z}F(Z/H)=(1+\tau)(K-H)<0 .
\]
This proves **strict stationary closure for \(p\ne q\)**, and closes all of Part 1's negative region using (1) alone plus the exact loads. No local CH hypothesis enters.

**The exact-load restriction is essential even here.** Consider two copies of \(\mathbb Z/4\) with shifts \(S_{00}=\varnothing, S_{01}=\{1,2\}, S_{10}=\{1\}, S_{11}=\{3\}\) as in Neon's Suite 6. Cross two-step shifts are 2 or 3, and adding the internal shift 3 cannot give zero. The internal 4-cycle connects both parts through the cross links. We have \((a,b,p,q)=(3/4,0,1/2,1/4)\), so \(Q_2=(3X^2-XY)/16\). It is \(-1/16\) at the non-exact masses \((1,4)\). Thus the conclusion excludes the negative region on (2), without asserting copositivity in free variables.

### 1.3 Sharpening to the half-ratio bound and the quadratic criterion

We prove \(D\ge 2Z/H\) and \(D\ge Z/K\). For \(p>q,\ u>0\), substitution gives
\[
 \frac{H^2}{2Z}F(2Z/H)=(1+\tau)(2K-H),\qquad
 \frac{K^2}{Z}F(Z/K)=-(H-K)(H-2K).
\]
So \(H\ge2K\) gives both. In the exceptional range \(H<2K\), it suffices to prove \(D\ge2Z/H\), since that threshold is larger. Necessarily
\[
 p>1/2,\qquad q<1/2,\qquad \tau>T:=\frac{q(1-2q)}{p(2p-1)}.    \tag{7}
\]

**Two geometric facts.** Inside block 1 let \(d=d_{11}/n_1,\ \eta=1/n_1\), with \(\eta=0\) in the limit. At a fixed vertex of block 0 the out- and in-sets in block 1 have relative sizes \(p,q\). No arc goes from the former to the latter. Each member of the latter set receives at least \(d-e\) internally within that set, in normalized units. Counting unordered pairs gives \(d-e\le(q-\eta)/2\). Consequently
\[
                     b\ge L:=\max(0,3p+3q/2-2).                \tag{8}
\]
For the other fact, suppose \(b<v=q-e\). Then \(3d+\eta>p+2e>1/2\). Every connected component of the underlying internal graph has relative size at least \(3d+\eta\) by (1) on that component with uniform weights. Hence it is connected. Its closed undirected neighborhoods have size \(h=2d+\eta>1/3\) in normalized units. A shortest path of length six would give three disjoint closed neighborhoods at positions \(0,3,6\). Thus diameter is at most five.

For vertices \(i\) of block 1 let \(Q_i,P_i\) be their outgoing and incoming sets in block 0, of sizes \(q,p\). On \(i\to j\), \(Q_j\) misses \(P_i\), so \(|Q_j\setminus Q_i|\le e\) in normalized units. Equal sizes give the reverse difference bound as well. Along shortest paths charge \(e\) per edge. Averaging the difference over ordered pairs, using column regularity, yields
\[
             q(1-q)\le e(5-4h)<11e/3\quad\text{if }e>0,          \tag{9}
\]
and \(q(1-q)\le0\) if \(e=0\). In the samples for the digraphon, the strict margin \(3d>1/2\) forces connectivity by (1) and the uniform degree estimates. All distances used are bounded by five, so the \(o(1)\) errors in adjacent set differences remain \(o(1)\). The average tends to \(q(1-q)\) by the column estimates. This justifies (8)–(9) there as well.

**Case \(q\ge1/3\).** If \(D<2Z/H\), (4) and (7) imply
\[
 b<\frac{2(p-q)^2}{q+p\tau}+\frac{3q-1}{\tau}
 \le\frac{(2p-1)(p+2q-1)}{1-2q}=:b_*\le v .
\]
The middle inequality evaluates the decreasing expression at \(T\). The last follows from \(2p-1\le1-2q\) and \(v>0\). Write \(U=2p-1,\ V=1-2q\). Thus \(0<U\le V\le1/3,\ e=(V-U)/2\). By (8),
\[
 0<4V(b_*-(3p+3q/2-2))=2U+2U^2-10UV-V+3V^2.
\]
If \(V\ge U+1/9\), convexity in \(V\) contradicts this. The values at \(U+1/9\) and \(1/3\) are \(-5U^2+5U/9-2/27\) and \(2U^2-4U/3\), both negative. Thus \(e<1/18\). But (9) would imply \(2/9\le q(1-q)<11/54\), impossible.

**Case \(q<1/3\).** Since \(a\le1\), \(\tau\le3q/(3p-1+b)\). Together with (7) this forces \(p>5/9\). Indeed on \([1/2,5/9]\),
\[
 (1-2q)(3p-1)-3p(2p-1)\ge4p-1/3-6p^2>0
\]
by checking the endpoints of the concave quadratic. Using \(D=b\tau+1-3q\), \(q/\tau\ge (L+3p-1)/3\) and \(q+p\tau\ge q+pT\), we have
\[
 \frac{DH-2Z}{\tau}\ge
 W=(1-3q)\left(p+\frac{L+3p-1}{3}\right)+
 \frac{2Lq(p-q)}{2p-1}-2(p-q)^2 .
\]
Here is a short exact polynomial certificate for \(W\ge0\). Write
\[
 A=(5/9,2/9),\ B=(5/9,1/3),\ C_0=(2/3,1/3),\
 D_0=(1,0),\ E=(2/3,0).
\]
On \(L=0\), the polynomial is concave with values \(13/81,1/27,1/9\) at \((5/9,0),A,E\). On the remaining polygon use triangles \(ABC_0,AC_0D_0,AD_0E\). There \((2p-1)W\) is the cubic
\[
 G=(2p-1)[(1-3q)(3p+q/2-1)-2(p-q)^2]+2(3p+3q/2-2)q(p-q).
\]
For a triangle with ordered vertices \(a,b,c\) take the symmetric trilinear polarization of the degree-three homogenization at every triple of vertices lifted to last coordinate 1. In order \(aaa,aab,aac,abb,abc,acc,bbb,bbc,bcc,ccc\) the values are

| Triangle | Polarized values |
|---|---|
| \(ABC_0\) | \(1/243,13/1458,13/486,59/4374,43/1458,23/486,10/729,17/729,8/243,1/27\) |
| \(AC_0D_0\) | \(1/243,13/486,16/243,23/486,5/54,5/27,1/27,5/54,1/6,0\) |
| \(AD_0E\) | \(1/243,16/243,1/81,5/27,8/81,7/243,0,1/9,2/27,1/27\) |

Each value is the third mixed finite difference at zero divided by six. Evaluating the trilinear form on three copies of a convex combination proves the sign. This completes the exceptional case.

Thus **\(2J_t\le(\sigma-1)\Lambda\) and \(C\le1\)** hold throughout the two-block class. The constant is sharp. Use two independent parts of sizes \(k^2,k\) and orient from the larger to the smaller except on the pairs with the same residue modulo \(k\), which point back. For \(k\ge3\) the graph is strong, as a move from one large-part residue through the small part can reach any different residue. The per-vertex equations are \(x_0+3(k-1)x_1=1,\ 3kx_0+x_1=1\), with both solutions positive. Here \(p=1-1/k,q=1/k,\ \tau=(3k-1)/(k(3k-4))\). Thus \(kH\to2,\ kZ\to1,\ D=a-(3p-1)\tau\to1\), giving \(\rho=Z/(HD)\to1/2\).

## 2. Exact loads, monotone tilts and stationary averaging

### 2.1 What changes at an exact load

The score is \(\mathcal S=\sum_i\pi_i(r_i-s_i)/s_i\), the incoming gap is \(J_t=\sum_i\pi_i(t_i-s_i)/s_i\), and \(\rho=J_t/((\sigma-1)\Lambda)\) when \(\sigma>1\). The original walk has \(P_{ij}=A_{ij}x_j/s_i\), stationary law \(\pi\), \(\nu_i=\pi_i/s_i,\ z_i=\nu_i/x_i\), and \(f_{ij}=\nu_i A_{ij}x_j\). Write \(\Delta=\sigma-1,\ g=t-s,\ m=\nu/\Lambda,\ h_i=m_i/x_i=z_i/\Lambda\). The load equation and two arc sums give
\[
 r_i-s_i=\Delta-g_i,\quad x^\top g=0,\quad
 \mathcal S=\Lambda(\Delta-m^\top g),\quad J_t=\Lambda m^\top g .
\]
The purely \(s,\pi\) version, with adjacency fixed, is
\[
 \mathcal S=(n-1-3\sum_i s_i)\sum_i\pi_i/s_i
      +1-\sum_i\frac{\pi_i}{s_i}\sum_{j\to i}(1-3s_j).
\]
Every vertex has an incoming arc, so \(0<x_i<1/3,\ 2/9<s_i<1/3\). On \(i\to j\), \(O_j\subseteq O_i\) is impossible, since then \(s_i\ge x_j+s_j\) contradicts the two loads.

The more useful consequence is a **second stationary chain**. Put \(L=M\operatorname{diag}(x)\). Its row sums equal 1. The stationary equations for \(P\) give \(m(I_i)=h_i s_i\), so
\[
 L^\top m=m,\qquad M^\top m=h,\qquad
 C=m^\top M m=\sum_i x_i h_i^2,\qquad 0<h_i\le3.                 \tag{10}
\]
Indeed \(m_i+3m(I_i)=h_i(x_i+3s_i)\). The last bound uses \(m(V)=1\). Thus \(1\le\sigma C\) by Cauchy–Schwarz. This explains the role of all the row equations, beyond the bound on \(s_{\max}/s_{\min}\). With general positive weights the same calculation gives \(M^\top m=\operatorname{diag}(Mx)h\). Also the common \(\Delta\) in the score becomes the row-dependent \(\sigma-(Mx)_i\). On Astra 119's five-vertex example the chosen weights have loads \(8,10,7,8,8\) and score \(-1/25\). The unique exact solution has third coordinate \(-10/41\). The mechanism above is unavailable there. It does not by itself prove the general sign.

### 2.2 Tilt derivatives and the exact endpoint

For \(B_0=\sum x_i s_i,\ \alpha_i=x_i s_i/B_0,\ \ell_i=\log z_i\), let \(\bar\ell=E_\alpha\ell,\ l=\ell-\bar\ell\). Write \(F=g/s,\ G=(r-s)/s\) componentwise. For either observable \(V\), define \(\bar V=E_\alpha V\). Its power tilt has the exact local expansion
\[
 \frac{E_\alpha[V e^{\beta\ell}]}{E_\alpha[e^{\beta\ell}]}
 =\bar V+\beta E_\alpha[(V-\bar V)l]
       +\tfrac12\beta^2 E_\alpha[(V-\bar V)l^2]+O(\beta^3).
\]
This follows by dividing the two exponential series after centering. The finite sums are analytic near zero. In particular,
\[
 \begin{array}{lll}
 J_0=0,&J'_0=B_0^{-1}\sum x_i g_i l_i,&J''_0=B_0^{-1}\sum x_i g_i l_i^2,\\
 S_0=\sigma\Delta/B_0,&
 S'_0=B_0^{-1}\sum x_i(\Delta-g_i)l_i,&
 S''_0=B_0^{-1}\sum x_i(\Delta-g_i-S_0s_i)l_i^2.
 \end{array}                                                     \tag{11}
\]
Here \(S_\beta=\mathcal S^{(\beta)}\), \(J_\beta=J_t^{(\beta)}\). At every order \(S_\beta=\Delta E_{\alpha_\beta}(1/s)-J_\beta\).

For a proper nonempty upper level set \(U\) of \(z\), the total \(f\) crossing either way is equal and positive. Dividing incoming crossing flows by their smaller tail \(z\) and outgoing ones by their larger tail \(z\) gives
\[
 \sum_{i\in U}x_i g_i
 =\sum_{i\notin U,j\in U} f_{ij}/z_i-\sum_{i\in U,j\notin U} f_{ij}/z_i>0.
\]
This cut proof gives the monotone family by positive combinations of steps, including \(J'_0>0\) unless \(z\) is constant. It also works for signed increasing test functions before normalization. The raw logarithm need not be positive, so a logarithmic probability tilt needs a positive shift on the attained levels.

Thus \(\beta=0\) gives exactly the quadratic identity and no slack. A graph with \(\sigma<1\) fails every admissible tilt. If \(\sigma=1\) and \(z\) varies, every strictly increasing tilt is negative. If \(\sigma>1\), continuity suffices for some small interval depending on that graph. This does not give a uniform positive exponent. The linear choice recovers the original circulation, while exponent two has its own cancellation. In fact the edge flow associated to a tilt is proportional to \(x_i x_j\phi(z_i)A_{ij}\). For it to be stationary for the original \(P\), uniqueness forces \(\phi(z_i)/z_i\) constant on the attained levels. This is the precise uniqueness statement for the one-step coupling.

### 2.3 A sufficient condition for the whole power interval

**Theorem.** If \(C\le1\), then \(S_\beta\ge0\) for every \(0\le\beta\le2\). The range \(0\le\beta\le1\) can be replaced by any positive nondecreasing \(\phi(z)\) for which \(\phi(z)/z\) is nonincreasing. For \(1\le\beta\le2\) there is a quantitative inequality. Define
\[
 U_\beta=\sum_i x_i h_i^\beta(r_i-s_i),\qquad
 E_{R,\beta}=\sum_{\{i,j\}\ {\rm nonedge}}x_i x_j(h_i-h_j)
                         (h_i^{\beta-1}-h_j^{\beta-1}).
\]
Then unconditionally
\[
 U_\beta\ge 1-C+E_{R,\beta}\quad (1\le\beta\le2),\qquad
 \boxed{U_2=1-C+\sum_{\{i,j\}\ {\rm nonedge}}x_i x_j(h_i-h_j)^2.} \tag{12}
\]
The sign of \(U_\beta\) equals that of \(S_\beta\). In particular the hypothesis \(C\le1\) is only sufficient.

**Proof for \(1\le\beta\le2\).** On a stationary \(L\)-step take \(Y=h_i,\ Z'=h_j\). The marginals coincide. Write \(\gamma=2-\beta,\ f(y)=y^{-\gamma}\). Subtracting \(E_{R,\beta}\) from the nonedge sum leaves \(\sum_i x_i h_i^{\beta-1}m(R_i)\). Substitute \(m(R_i)=1-m_i-h_i s_i-(Am)_i\) and \(x_i+3s_i=1\). Since \((Lh)_i-h_i=3((Am)_i-s_i h_i)\), this gives
\[
 U_\beta=E_{R,\beta}+\tfrac13 E[f(Y)(3-2Y-Z')].                 \tag{13}
\]
For \(\gamma=0\) this is the equality in (12). To lower-bound the expectation one may maximize \(E[f(Y)Z']\) by pairing ascending \(Y\)'s with descending \(Z'\)'s. This is the rearrangement inequality, or a succession of two-entry swaps. The finite stationary coupling is rational, so one may repeat entries using a common denominator. The extremizing joint distribution is symmetric. For general finite real masses the same argument uses opposite quantiles on \([0,1]\).

For \(0<a,b\le3\) one has
\[
 (f(a)-1)(3-2a-b)+(f(b)-1)(3-2b-a)\ge0.                         \tag{14}
\]
On the same side of 1 the signs give this immediately. For \(a=1-r,\ b=1+t\) with \(0<r<1,\ 0<t\le2\), put \(A=f(a)-1,\ B=1-f(b)\). We need \(A(2r-t)+B(2t-r)\ge0\). If \(r\ge2t\), then \(A\ge B\) by convexity and monotonicity. If the two coefficients are nonnegative there is nothing to check. For \(t\ge2r,\ \gamma>0\), \(A/B\) is nondecreasing in \(\gamma\), since it is the ratio of integrals of \(u^{-1-\gamma}\) over \([a,1]\) and \([1,b]\). It suffices to check \(\gamma=1\). Multiplication by \(ab\) gives
\[
 2r^2+(3r^2-2r)t+(2-3r)t^2.
\]
For \(r\ge2/3\) use concavity on \([0,2]\) and endpoint values \(2r^2,8(1-r)^2\). For \(r<2/3\) the minimum at \(t=r/2\) is positive. The constant \(f\) case is immediate. Pairing (14) symmetrically proves (12), since \(EY=EZ'=C\).

At exponent two there is also a directed edge identity
\[
 \sum_i x_i h_i^2 g_i=\sum_{i\to j}x_i x_j(h_i-h_j)^2.
\]
Indeed the mixed term \(\sum_{i\to j}m_i m_j=\sum_j x_j h_j^2s_j\) by stationarity. Completing to all unordered pairs recovers (12).

**Proof for the remaining tilts.** Let \(p_i=x_i/\sigma\), let \(w\) be the probability proportional to \(x_i\phi(z_i)\), and write \(d=w-p,\ e=m-p\), with norm \(\|d\|^2=\sum_i d_i^2/p_i\). We have
\[
  \|d\|^2\le\|e\|^2=\sigma C-1=:R_0^2\le\sigma-1.
\]
Indeed \(m_i/w_i\) is nondecreasing in \(h_i\), as is \((m_i+w_i)/p_i\). Hence \(\sum(m_i-w_i)(m_i+w_i)/p_i\ge0\) by a single sign change and equal total masses. This covers powers from zero through one. Also \(\sigma\ge1\) by (10).

Using \(Mx=\mathbf1,\ M^\top m=h\) and both zero sums,
\[
 3w^\top g=x^\top M d
     =\sigma\left(\sum_i d_i e_i/x_i-e^\top M d\right).
\]
As \(0\le M_{ij}\le3\), subtracting the constant matrix \(3J/2\) bounds the absolute bilinear term by \(3\|e\|_1\|d\|_1/2\le3R_0^2/2\). Thus \(w^\top g\le(1/3+\sigma/2)R_0^2\le\Delta\) if \(\sigma\le4/3\). For larger totals, \(E_p g=0\) and \(-1/3\le g_i\le\sigma-2/3\) by the load law and disjointness. Averaging \((g_i+1/3)(\sigma-2/3-g_i)\ge0\) and applying Cauchy–Schwarz gives
\[
 w^\top g\le R_0\sqrt{(\sigma-2/3)/3}\le\Delta\qquad(\sigma\ge7/6).
\]
This proves the theorem. The argument only uses finite sums. It applies unchanged to regular quotients by using the matrix with diagonal \(1-a_i\) and off-diagonal \(3p_{ij}\), and the block masses. In that convention \(g=(M^\top-M)x/3\), the diagonal contributes zero to pair differences, and unordered cross nonedges have coefficient \(1-p_{ij}-p_{ji}\).

**A simpler check on two blocks.** For \(p\ge q\), let \(c=(p/q)^\beta\). The normalized tilt has mass ratio \(c\tau\), and its mean of \(g\) is \(X(p-q)\tau(c-1)/(1+c\tau)\), increasing in \(c\). At exponent two this is \(X(p+q)Z/K\le XD\). Thus §1 also directly proves the whole interval, and covers every tilt whose ratio on these two levels lies between 1 and \((p/q)^2\).

**Crown correction.** In Neon's self-converse crown the ratio is \(z_V/z_U=k-1\), since the cross probabilities are \((k-1)/k,1/k\). The chain alternates sides, so \(\alpha_\beta(V)/\alpha_\beta(U)=(k-1)^{\beta-1}\). The displayed extra factor of two in Neon's ratio is erroneous. With \(c=(k-1)^{\beta-1}\) the score is
\[
 S_\beta=\frac{k-2}{1+c}\left(\frac32-\frac{c}{3k-4}\right).
\]
This reproduces \(12/13\) and \(-84/533\) at \(k=10,\beta=2,3\) and \(-1/10\) at \(k=3,\beta=5\). The endpoint 2 is sharp for any universal power interval. For each fixed \(\beta>2\), large crowns fail.

### 2.4 Minimax, exact second neighborhoods and a minimum counterexample

Writing \(T\) also for the incidence matrix, minimax applied to weighted SNC gives a probability \(\mu\) with \((T-A)^\top\mu\ge0\) coordinatewise. This is a simultaneous certificate for all weights. There is no corresponding choice of \(m\) in general. In a saturated graph each nonedge has a reverse two-path in both orientations, so \(T=R\) exactly. Here saturation means that no missing arc can be added without creating a digon or directed triangle.

Take independent sets of sizes \(2,2,1,1\) around a directed 4-cycle to form \(H\), with all prescribed cross-arcs. Form \(D=C_4[H,1,1,1]\). The nine rows in order, using zero-based labels, are
\[
 (236,\ 236,\ 46,\ 46,\ 56,\ 016,\ 7,\ 8,\ 012345).
\]
Both substitutions preserve strong connectivity and exclude directed triangles and digons by projecting any cycle leaving a fiber. Reversal preserves the graph up to isomorphism, by reflecting each cycle with its indicated sizes. Direct solution gives
\[
 13811 x=(410,410,470,470,920,770,3527,3428,3461),\quad
 \sigma=13866/13811 .
\]
The two deficit vectors are
\[
 13811(T-A)x= (-119,-119,-249,-249,-49,21,33,-11,77),\qquad
 13811(R-A)x= (291,291,221,221,-49,21,33,-11,77).
\]
Each of the first four vertices misses its twin at distance two. The missing twin mass changes the sign. In both directions, with \(D_*=4597251620870825586104000\),
\[
 \nu^\top(T-A)x=-145322279668422748621/D_*,
 \qquad
 \nu^\top(R-A)x=67008561202280398547379/D_*.
\]
The verifier solves for a positive integer vector \(w\) with \(w_i s_i=x_i w(I_i)\) and divides by \(w^\top s\). It checks the reverse directly. This is a failure even for simultaneous positive exact laws. It is unsaturated and has twin rows. Another exact example \(C_4[H,H,H,H]\) gives \(-687200/1026674447\).

**Computer-assisted minimum order.** Strong nontrivial examples have at least four vertices. The verifier covers every eligible graph up to relabeling through order eight. It chooses vertex 0 of maximum outdegree \(d\), and labels the nonempty cells \(O_0,R_0,I_0\) in that order. The middle cell is nonempty because any child must have an outneighbor outside \(O_0\), and that vertex cannot be 0 or an in-neighbor of 0. Thus \(1\le d\le n-3,\ 1\le |I_0|\le n-d-2\).

At each step the unassigned vertices are in ordered cells with identical incoming patterns from assigned rows and identical relations to the root. Select a maximum-outdegree vertex of the first cell. In each residual cell permute its new outneighbors to a prefix. These relabelings preserve every assigned row. Split each cell into that prefix and the remainder, propagating the new degree cap only to the rest of the selected cell and retaining all older caps. All permitted subsets of earlier targets are enumerated, with the root relation fixed. Therefore at least one branch follows any eligible graph. Prune digons, completed directed triangles, empty rows and \(i\to j,\ O_j\subseteq O_i\) when both rows are known. Check reachability in both directions at leaves, solve \(Mx=1\), retain \(x>0\), then check exact stationary scores. The counts include repeated isomorphism types.

| Order | Strong leaves after pruning | Positive law | Second score zero | Largest \(\rho\) when defined |
|---:|---:|---:|---:|---:|
|4|1|1|1|undefined|
|5|2|2|1|\(31214/710165\)|
|6|44|29|1|\(5/18\)|
|7|1706|651|4|\(328465/1168314\)|
|8|103860|24624|5|\(1/3\)|

All retained second scores were nonnegative. Together with the displayed example, this proves minimality on the stated one-sided and two-positive-law domains. It also shows why using the existence of a Hall or minimax witness to prescribe this particular stationary average loses information.

## 3. Walk bounds, multiblock tests and the half-ratio obstruction

### 3.1 Triple counting and a four-step concentration theorem

Write \(Q_i=\sum_{j\in O_i}x_j^2\). Since the children of \(i\) can send only into \(O_i\cup T_i\), counting the internal arcs at most once per unordered pair gives
\[
 s_i x(T_i)\ge\sum_{j\in O_i}x_j s_j-\frac{s_i^2-Q_i}{2}
 =\frac{s_i}{3}-\frac{s_i^2}{2}+\frac{Q_i}{6}.
\]
Thus \(x(T_i)/s_i-1\ge -1/2+x_i/(3s_i)+Q_i/(6s_i^2)>-1/2\). This unconditional triple bound also applies to the stationary averages. It is not claimed sharp. The negative example prevents a universal zero bound for this particular second-neighbor argument.

Here is a stronger use of paths of length at most four. It will also handle compositions. On any nontrivial strong triangle-free oriented base suppose
\[
        c_i=\lambda_i X_i,\quad 0\le\lambda_i\le1,\quad X_i>0,
 \qquad c_i+3S_i=1,\quad S_i=X(O_i).
\]
Let \(P_{ij}=A_{ij}X_j/S_i\) on the base, with stationary law \(p\), and put \(b_i=(1-c_i)^{-1},\ m_i=p_i b_i/E_p b\). Then
\[
                         \boxed{4\sum_i\lambda_i m_i^2\le1.}       \tag{15}
\]
Equality requires the base to be \(C_4\) and every \(\lambda_i=1\). For the original law \(\lambda_i=1,\ X_i=x_i\), this is a concentration bound for the actual dual measure on **all** such graphs.

**Proof.** \(X_i\le1/3\) by an incoming arc, so \(1\le b_i\le3/2\). Four consecutive walk vertices are distinct, hence \(p_i\le1/4\). Let \(\delta\) be the total probability outside the four largest \(p_i\), and let \(p_4\) denote the fourth largest value. The contributions of the top four and of the rest to \(\sum p_i(1-4p_i)\) are at least \(4p_4\delta\) and \((1-4p_4)\delta\), respectively. Therefore
\[
 \sum_i p_i(1-4\lambda_i p_i)b_i^2\ge
 \max(\delta,E_p(1-\lambda)).
\]
The second bound follows termwise. To prove (15) it suffices to dominate \(\operatorname{Var}_p b\) by this left side. For \(\delta\ge1/5\) use the elementary variance bound \(1/16\) from the range of \(b\).

Otherwise a stationary walk on five consecutive positions stays in the top four with positive probability by the union bound. Repetition forces a 4-cycle, and chords are forbidden. Each top row has a unique top successor. For a stationary step \(i,j\),
\[
 E(1-P_{ij})=\sum_i p_i(1-\sum_j P_{ij}^2)\le3\delta.
\]
Outside tails cost at most \(\delta\). On top rows with top successor probability \(u\), the cost is at most \(2(1-u)\), and total entering flow to the outside is at most \(\delta\).

On that step \(c_j=\lambda_j P_{ij}(1-c_i)/3\), so
\[
 |c_j-1/4|\le |c_i-1/4|/3+(1-P_{ij}+1-\lambda_j)/3.
\]
Take expectations and move the first term to the left. Since \((b_i-4/3)^2\le(4/9)|c_i-1/4|\) on \([0,1/3]\), by \(|4c_i-1|\le(1-c_i)^2\), we obtain
\[
 \operatorname{Var}_p b\le(2/3)\delta+(2/9)E_p(1-\lambda).
\]
This is strictly below the preceding maximum unless both arguments vanish. Then the graph is \(C_4\) and all coefficients equal 1. Its unique loads are uniform and equality holds.

**Consequence for arbitrary numbers of fibers.** Substitute regular internal graphs \(H_i\) of size \(n_i\) and in/outdegree \(d_i\) over a strong shortcut-free base with complete prescribed joins. Internal SNC gives \(\lambda_i=(1+3d_i)/n_i\le1\). With positive exact global load, each internal load is constant by invertibility and the constant external contribution. Its mass \(X_i\) satisfies the equation above. The normalized stationary measure is uniform within each fiber and has fiber masses \(m_i\) as in (15). Indeed internal incoming and outgoing terms cancel in \(m_v s_v=x_v m(I_v)\), leaving the base balance \(m_i S_i=X_i m(I_i)\). Hence
\[
 C=\sum_i\lambda_i m_i^2+3\sum_{i\to j\ {\rm in\ base}}m_i m_j\le1.
\]
The underlying base graph is triangle-free because directed and transitive triangles are both absent. Its edge sum is at most \(1/4\). To see this, merge the masses of two nonadjacent positive vertices at whichever has larger neighboring mass. The sum cannot decrease, and iteration ends on a clique of size at most two. Combining with (15) proves the assertion and the full power window of §2.3. Equality \(C=1\) occurs exactly for \(C_4\) with all \(\lambda_i=1\). The composition can have arbitrarily many internal and cross-fiber shortcuts. This extends Neon's stationary result on those bases to the whole interval.

The walk also supplies the ordinary \(k\)-step ratio inequalities \(E[h(V_k)/h(V_0)]\ge1\) for every \(k\) by equal marginals. These concern ratios on sampled paths. The nine-vertex failure shows that a support count at distance two cannot be substituted for them in the proposed stronger statement.

### 3.2 A genuine three-block counterexample to the half-ratio bound

Take \(v>3r,\ r,m,h\ge1\) integers. In this construction only, \(m,h\) count private vertices. Use \(v\) vertices \(X_i\) indexed cyclically, \(m\) vertices \(Y_{ij}\) per index, and \(h\) vertices \(Z_{ijk}\) per \(Y_{ij}\). Use exactly the following arcs.

* \(X_i\) points to the next \(r\) cyclic \(X\)'s and its \(m\) private \(Y\)'s.
* \(Y_{ij}\) points to every \(X\) except \(X_i\) and the \(r\) predecessors of \(X_i\) in the cyclic graph. It also points to its \(h\) private \(Z\)'s.
* \(Z_{ijk}\) points to every \(X\) except \(X_i\).

The cyclic part is strong and every other vertex is accessible from it and returns to it. There are no digons. An all-\(X\) triangle would need total positive displacement at least \(v\). A triangle using two \(X\)'s and one \(Y\) would return to an excluded predecessor, and an \(XYZ\) triangle would return to the excluded \(X_i\). These exhaust the possibilities. Writing \(l=v-r-1\), the outgoing and incoming counts by part are
\[
 D^+=\begin{pmatrix}r&m&0\\ l&0&h\\ v-1&0&0\end{pmatrix},\qquad
 D^-=\begin{pmatrix}r&ml&mh(v-1)\\1&0&0\\0&1&0\end{pmatrix}.
\]
Thus this is a **biregular three-block** example. In particular no negative result here depends on an unrealized array of densities.

Set \(v=3r+1,\ m=2r,\ h=r\). Every outdegree is \(3r\), every \(x_i=1/(9r+1)\), and stationary masses on the three parts are \(9/17,6/17,2/17\) by the lumped transitions. The \(X\) indegree is \(L=r+4r^2+6r^3\). The other two indegrees are 1. Thus with \(n=(3r+1)(1+2r+2r^2)\),
\[
 \rho=\frac{9L+8-51r}{17(n-1-9r)}\longrightarrow\frac9{17}.
\]
Twice the numerator minus the denominator is \(6r^3-64r^2-16r+16\), positive at 11 and increasing thereafter. At \(r=11\), \(n=9010\), \(\rho=37888/75735>1/2\), and \(\mathcal S=75694/561>0\).

A smaller exact witness uses \((v,r,m,h)=(40,13,30,4)\), with \(n=6040\). The per-vertex load triple and the unnormalized **part masses** of \(\nu\) are
\[
 x=(991,886,3433)/119380,\qquad
 w=(1,4430/6583,60832760/254426367).
\]
Indeed solve \((I+3D^+)x=\mathbf1\) and \(w_i(D^+x)_i=x_i((D^+)^\top w)_i\). Using \(t=D^-x\) and the part sizes \(v,vm,vmh\) gives
\[
 \rho=\frac{424790207447861}{849474432162642}>\frac12,\qquad
 \mathcal S=\frac{4246842247147810}{19154205897021}>0.
\]
The verifier builds every arc of both witnesses, checks all short exclusions and connectivity, then verifies both count matrices and stationary balance. Neither graph has positive reverse load, since the last coordinates of the two reverse solutions are respectively \(-883/42260\) and \(-7091/119380\). There is no global minimality claim for these ratio witnesses. The half bound remains open here for graphs with both exact laws positive. Replacing every vertex by a circle with internal forward length \(1/3\) as in §3.4 gives the same ratio on an atomless three-block digraphon.

### 3.3 Exactly where a block-only SNC proof stops

For \(k\) biregular blocks let \(M_*\) be the matrix of loads on part masses, with off-diagonal entries \(3p_{ij}\) and diagonal \(1-a_i\). Set
\[
 H_*=J-(2M_*+M_*^\top)/3.
\]
Equation (1) gives the test that \(H_*w\) cannot be strictly negative for \(w\ge0\), and similarly on every principal submatrix in both directions. Here is a **minimal block-count algebraic obstruction** to deducing CH from just those tests, the scalar orientation restrictions and inverse positivity. Set
\[
 E=\begin{pmatrix}12&1&-3\\68&12&-66\\-59&16&16\end{pmatrix},
 \quad K=2E-E^\top=\begin{pmatrix}12&-66&53\\135&12&-148\\-115&98&16\end{pmatrix},
 \quad M_*=J-K/256 .
\]
All diagonal entries of \(M_*\) lie in \((0,1]\), each cross density is positive and opposite densities sum to at most one. We have \(H_*=E/256\). The middle column of \(E\) is strictly positive and \((5,0,1)E=(1,21,1)>0\). These certify both full tests by taking nonnegative linear combinations of rows in each direction. For pairs \(01,12\) there is a positive row and a positive column. For pair \(02\) the determinant is \(12\cdot16-3\cdot59=15>0\) with positive diagonals and negative off-diagonals, giving a nonnegative inverse. Singletons are immediate.

Yet \(K\mathbf1=-\mathbf1\), so \(X=(256/769)\mathbf1,\ \sigma=768/769<1\). Also
\[
 (M_*-J)^{-1}=\frac{256}{30078}
 \begin{pmatrix}14696&6250&9132\\14860&6287&8931\\14610&6414&9054\end{pmatrix}>0 .
\]
The transpose has a positive law by applying the transposed inverse to \(\mathbf1\) and normalizing by one plus the sum. Scaling 256 to any larger denominator preserves the signs and drives the densities to \(1/3\). The one- and two-block cases cannot exhibit such a failure by (1) and §1.2. This array is **not** a claimed triangle-free digraphon. Taking its positive entries literally as constant connection probabilities would create triangles. The obstruction concerns the relaxation only, including the inverse at the quotient level.

### 3.4 Exact stress tests

The independent verifier uses integer elimination, products checked against the original systems, and rational arithmetic. Every reported finite stationary law is checked by balance and positivity. The derivative checks substitute rational symbols for the logarithms in the quotient and covariance formulas, with the analytic differentiation proved in (11). They do not numerically approximate transcendental quantities.

* **Neon 46.** All nine Suite 7 examples and both orientations give \(T=R\) and positive stationary and second scores. Another 43 eligible orientations cover the explicit crowns, the pointwise and bilinear witnesses, the cyclic two-orbit and unequal examples, the regular compositions and the higher-girth controls from the replay, all recomputed with coefficient 3. They have nonnegative second scores. The replay covers named inputs. The deleted heuristic trials are outside its scope.
* **Non-Abelian three and four blocks.** Use the right shifts of \(S_3\) on six labels per block. Greedily try whole orbits in seeded order, rolling back any orbit that would introduce a loop, digon or directed triangle. Every other trial also attempts an orbit deletion. Check strong support and all row and column profiles. Each finite vertex becomes an atomless circle with all prescribed inter-circle links. Within a circle of block \(i\) use positive forward distance less than \(a_i/36\), with \(1\le a_i\le12\). Three such steps cannot go around the circle, and projection excludes short cycles leaving it. These are genuine regular-block digraphons invariant under a non-Abelian action. No assertion about the absence of any additional symmetry is needed.
* For circle masses \(x_i\) constant per block the equation is \((\operatorname{diag}(a_i/12)+3D^+)x=\mathbf1\). The external balance determines the stationary density because internal terms cancel. Inside each circle the second-only interval has the same length as the first, so these two contributions cancel in the second score. Between different circles an additional internal step cannot make a new second-only pair. The \(a_i=12\) case preserves the finite loads, sign of each score and \(\rho\), though normalization of scores changes. The code also tries one seeded length profile per strong trial and skips singular systems and nonpositive loads.
* **Irregular and composite graphs.** Starting with a directed Hamilton cycle, try all arcs in seeded random order and keep every legal addition. Check saturation by \(T=R\) and retain the irregular bilateral antichains with two positive exact laws. Separately test all ordered 4-tuples of fibers from the independent graphs of orders \(1,2,3\), the directed 4-cycle, \(I(7,2)\), and the six-vertex crown.

| Family | Trials or eligible checks | Results |
|---|---:|---|
| \(S_3\), three blocks | 1,200 trials, 798 eligible profiles, 790 with positive \(\rho\), 400 finite replays including 345 unsaturated | Maximum \(\rho=212012525/600288703\) |
| \(S_3\), four blocks | 1,200 trials, 128 eligible profiles, 128 with positive \(\rho\), 62 finite replays including 49 unsaturated | Maximum \(\rho=110479546389666322805/378733682717623864449\) |
| Cyclically seeded irregular SBAs | 9,000 attempts, 41 retained, both directions | All \(T=R\) and both scores nonnegative |
| \(C_4\) compositions | 1,296 ordered choices | No negative second score in this menu. The nested counterexample uses a different fiber |

All entries in this table also passed \(C\le1\) and the exponent-two sign. These are finite results, with possible repetitions. The three-layer constructions show why the observed half-ratio behavior in this table cannot be extrapolated.

## 4. What remains

The two-block determinant, the concentration estimate, the exact nonedge energy identity, the interpolation criterion and the counterexamples are separate formalization targets. The determinant proof through §1.2 needs no analytic machinery beyond the existing weighted SNC input. The exponent-two identity and the four-step concentration bound are finite-sum statements. The stronger two-block factor requires the additional geometric and polynomial certificates in §1.3. The minimum-order proof would also need certification of its enumeration.

**One remaining lemma for this route.** For a nontrivial strong triangle-free oriented graph with \(Mx=\mathbf1,\ x>0\), let \(m\) be the stationary probability for \(L=M\operatorname{diag}(x)\), \(h=M^\top m\). Define
\[
 \mathcal E=\frac13\sum_{ij}m_i L_{ij}
        (h_i^{-1}-1)(3-2h_i-h_j)\ge0 .
\]
Prove, in at least one orientation on every saturated bilateral antichain with both exact laws positive and 3-vertex-connected underlying graph, that
\[
 \boxed{\displaystyle
 \sum_{i\to j}m_i m_j-2\sum_{\{i,j\}\ {\rm nonedge}}m_i m_j
       \ \le\ \mathcal E .}                                     \tag{16}
\]
The left side equals \(C-1\) by expansion. Equation (13) at exponent one gives the **exact** equality \(\mathcal S/\Lambda=1-C+\mathcal E\). Thus (16) is an equivalent reformulation of the remaining two-sided sign on this class. It separates a proved nonnegative correction from an unresolved density comparison. The stronger condition \(C\le1\) would suffice even without the correction. No universal sign of \(1-C\) is claimed.

For clarity about the reduction, a weighted failure of least order can be saturated by legal additions. Minimality, the signed-inverse argument and the two-cut reduction of [Astra 119, §§1–2](../astra119_wave_f_ch_strike/report.md) supply the stated hypotheses and \(B=(M-J)^{-1}\ge0\). In particular \(x=B\mathbf1/(1+\mathbf1^\top B\mathbf1)\) and the transposed formula for \(y\) give the same \(\sigma<1\). Either nonnegative score contradicts this because \(J_t\ge0\). Adding \(B\ge0\) to (16) therefore suffices for the reduction, but assuming it on an actual graph already forces \(\sigma<1\). Simply rewriting a contradiction on that domain is not a proof of nonexistence. The abstract three-block example pinpoints information missing from the quotient tests.

**Status.** The two-block problem on the exact regular quotient is proved. The stationary second-neighborhood conjecture and universal half-ratio conjecture are refuted. Unrestricted stationary closure and unrestricted CH(3) are **open here**, with (16) as the single outstanding inequality for this proof route.

### Reproduction

Run from the supplied checkout with assertions enabled.

```sh
python3 -u -B -W error /mnt/c/Users/briel/code/datg/tools/audit_zero_float.py /mnt/c/Users/briel/code/datg/studies/targets/ch/astra120_stationary_ch3_proof_strike/verify_astra120.py
```

**Audit passed.** The supplied command returned exit code 0. The auditor counted 11,003 AST nodes, zero float or complex literals, zero raw division operators and standard-library imports only. The replay finished with zero warnings and zero bytecode cache directories. The directory contains only this report and the verifier.
