# Astra 118 · How Directed Arithmetic Tensor Geometry can attack exact CH

**Verdict.** General CH and CH(3) remain open in this study. My first choice is to work on the *smallest weighted support*, retain both optimal distributions, and prove that this support has a reducible cut. I give an exact cleanup theorem for one substantial type of cut, a nearly complete system of links indexed by **any** cyclic interval \(I(qd+1,d)\). It places every exceptional vertex and removes every wrong cross-edge. Finding those links or a different reducible cut is the unsolved part. There is also a decisive negative result. **The proposed non-averaging extraction at every residual fixed point is false, even with uniform weights, even from a maximal starting extension.**

| Result established here | What it buys | What remains |
|---|---|---|
| A1–A2. Amplification, inverse positivity, exact arc-loss threshold | A single negative inverse entry or singularity suffices on a proposed minimal support. A strict counterexample can be taken with simultaneous primal and dual equations. | Exclude inverse-positive supports under the forbidden-walk condition. |
| A3. Two-weight interval cleanup, all \(q\ge3,d\ge1\) | A quantitative neighborhood of each fixed outer interval template is excluded from minimal weighted failures. Inner graphs can be arbitrary. No transitivity, identical interiors or exact regularity is assumed. | Template detection. For triangles the proof also needs a local discrepancy bound. |
| B1–B3. Residual counterfamilies and a positive guard | The ratio at **every** row can tend to zero. An explicit maximal starting extension fails after one step. On the saturated antichain subclass extraction is exactly weighted CH. | A genuinely easier selection principle, if one exists, needs extra information. |

All proofs below are mathematical arguments. [The verifier](verify_astra118.py) checks finite instances, controls and intermediate identities. No theorem here was submitted to Lean. “Here” identifies work derived for this study, without claiming priority over all prior literature.

**Conventions.** Graphs are finite, nonempty, simple and loopless. \(A_{xy}=1\) means \(x\to y\). Write \(O_x,I_x\) for open out- and in-neighborhoods, \(g\) for directed girth, \(n=|V|,\ r=\delta^+\), and \(QFree(q)\) for \(g>q\). A closed directed walk of positive length contains a cycle no longer than itself. The goal is \(qr+1\le n\). The cyclic interval \(I(n,d)\) has positive jumps \(1,\ldots,d\) modulo \(n\). \(X^+=X\cup N^+(X)\), \(b_j(X)=w(X^{+j}\setminus X^{+(j-1)})\). Distances and shells use **the base graph** unless indicated. All weights are nonnegative. The case \(q=2\) follows by counting unordered pairs.

## I. What the five approaches actually prove

The repository baselines are the [README](../../../../README.md), [catalog](../../../../DATG/CATALOG.md), [Helium B1](../helium_b1_sncq_shearer_cover/report.md), [Helium B2](../helium_b2_twoball_past_third/report.md), [Neon 33](../neon33_allq_v2_core_strike/report.md) and [Neon 10](../neon10_allq_ch_freiman_fenchel_gate2/report.md). The catalog reports 20 Core engines plus Bridges, 124,629 total lines and 2,427 theorems across the library. I use its scope descriptions. I did not rebuild or independently audit the library.

| Route | Sharp diagnosis | Information an exact argument would need |
|---|---|---|
| One integrated metric inequality | The odd-cycle metric survives the limiting integrated inequality for every \(\kappa>1/3\) at sufficiently large order. Variable prices also change the time each vertex spends on a boundary. | Keep the ordered entry and exit events, or replace the integral by support and cut information. |
| Ball lift and finite flags | A single radius \(q/3\) and the geometric lower envelope stop at \(3\log(3/2)\). A finite order-six certificate near \(0.3385\) is a benchmark, with **no proved universal finite-order barrier** at that number. | Use linked small scales, sharp equality structure or auxiliary graphs. A vanishing error at fixed \(q\) suffices by A1. |
| Averaged left residuals | The six-vertex fixed point defeats the telescoping average. B1 below defeats even the existential row assertion. The 25-vertex example separately defeats choosing an arbitrary minimum-degree root. | Keep the support of a failure and its simultaneous optimization conditions. Unrestricted fixed-point iteration loses these. |
| Singular values, moments and tracial SOS | On regular graphs the half-gap criterion closes CH, but near-extremal intervals have a large first Fourier mode. A gap bound or a few relaxed moments lose exact information. | Use the zero pattern of walks, signed minors and entrywise inequalities together. The full spectrum actually distinguishes the two indicated orders. |
| Atoms and additive structure | Transitivity supplies translates of minimum fragments and, where needed, passage to the dual direction. A general graph need not have a covering by equal atoms. | A local replacement certificate or a partition recovered from two different measures can replace translation. |

### I.1. Costs, balls and flags

[Ai–Yi, Lemma 4.1](https://arxiv.org/pdf/2612.36586#page=8) gives \(\sum z-r\ge\kappa\sum z_u(1-z_u)\) with \(\kappa=1/2000\) for \(0\le z_u\le1\) and every cycle of price at least two. The catalog records \(1/100\) for DATG's nonuniform refinement. At uniform price \(2/(q+1)\) even \(\kappa=1/2\) gives \(r/n\le(q+3)/(q+1)^2\), still above \(1/q\). A sharp leading coefficient as \(q\) grows does not settle a fixed cutoff.

For the B2 obstruction put \(d(i,j)=((j-i)\bmod (2m+1))/m\) and \(y=(1-d)_+\). Triangle inequalities hold by modular addition and every nontrivial closed circuit of distinct consecutive points costs at least \(2+1/m\). The mean of \(y\) over the other \(2m\) points is \((m-1)/(4m)\). With **strict** support \(y>0\) the proportion is \((m-1)/(2m)\), not \(1/2\) at finite \(m\). Including the distance-one endpoint gives \(1/2\). Either convention gives limiting left side \((3-\kappa)/4\) against \(1-\kappa\), strictly larger iff \(\kappa>1/3\). This is an obstruction to that relaxation. The claimed constant half-label on a cyclic tournament would violate the triangle constraint. For variable prices a vertex arriving at time \(a_u\) remains on the frontier until \(a_u+z_u\). Counting vertices entering by a given time cannot recover how many are still there.

For a smallest violation of \(r\le\rho n\), each proper forward ball \(B\) has \(|B^+\setminus B|>\rho(n-|B|)\) by applying minimality to the induced ball, or immediately if its boundary has size at least \(r\). Positive indegree keeps balls proper through radius \(q-1\). Thus the open \(k\)-ball has size \(>(n-1)[1-(1-\rho)^k]\). Complementary radii are disjoint in opposite directions off the root. Summation gives the familiar two-ball bound with limiting coefficient \(2\log 2\). B2 reports exact replay of \(69/200\) at flag order five, \(3qr\le4n\) for all \(q\ge2\) and \(25qr\le32n\) for \(q\ge5800\). The catalog's kernel flag benchmark is \(897/2500\), with a different scope.

At \(\rho=c/q,\ k/q\to s\), the envelope tends to \(1-e^{-cs}\). The interval \(I(qd+1,d)\) has open ball size \(kd\), fraction \(s\) of the other vertices. An exact triangle bound on the \(q/3\)-power would require \(1-e^{-c/3}\ge1/3\) in the limit. More generally these **lower bounds alone** are compatible with the interval data whenever
\[
 c\le\min_{s\text{ sampled}}\frac{-\log(1-s)}s .
\]
This minimum is greater than one for a fixed finite positive list. It changes with the smallest radius. In particular \(3\log(3/2)\) is **not** a universal obstruction for every two-radius or flag argument. The direction of this comparison matters. [Xiang's order-six preprint](https://hexagonmath.org/2612.00396v1) reports \(677/2000\) using an extra feedback-arc bound. [Correia's author page](https://www.tomdco.com/research/caccetta-haggkvist-triangles-033837) reports a smaller threshold. Neither supplies an impossibility theorem for finite flags. I did not replay either certificate.

### I.2. Residuals, spectra and fragments

For B1's \(G_6,H_6,w=(M,M,1,M,1,1)\), let \(\Phi,\Phi_2\) sum respectively the first and second boundary weights of the rows against root weights. The first three sums at the residual are \(D,8M,D\), \(D=2M^2+5M+2\). Passing to \(H_6\) shifts them left. Thus the loss for \(\Phi+\lambda\Phi_2\) is \((1-\lambda)(2M^2-3M+2)>0\) for \(0\le\lambda<1\). The ratio grows linearly for \(\lambda=0\) and tends to \(1/\lambda\) for fixed positive \(\lambda\). The latter ratio is bounded. On \(G_{25}\) root zero has shells \(4,4,3\), with \(8\to1\) returning to the first layer. Neither fact by itself disproves ordinary singleton SNC(3).

B1's cover diagnosis also survives intact. With multiplicities \(c_v\ge k\), subtracting the proposed lower side from the upper side gives \(\sum(c_v-k)w_v+q\sum_X\alpha_X b_1(X)\). This is automatically nonnegative. The genuine dual needs a nonzero nonnegative combination of the rows \(\mathbf1_{X^{+q}\setminus X^+}-(q-1)\mathbf1_{X^+\setminus X}\) that is nonnegative **at each column**. Uniform singleton coefficients work at diameter at most \(q\) and \(q\Delta^-+1\le n\).

For a doubly \(d\)-regular graph, the Schur argument gives \(d^q\le\sigma_2^{q-2}d(n-d)\) for \(q\ge3,\ d>0\). At \(\sigma_2\le d/2\) this forces \(n\ge(1+2^{q-2})d\). The only equality issue for CH is \(q=3,n=3d\). Equality forces each nonzero nonprincipal normalized eigenvalue \(z\) to have \(|z|=1/2,\ z^3=-1/8\), hence \(z^2=-\bar z/2\). Their sum is \(-1\), so their squares sum to \(1/2\), contradicting trace two. For \(I(qd+1,d)\) the Fourier magnitudes are \(|\sin(\pi jd/n)/\sin(\pi j/n)|\). With \(q\) fixed, their nonprincipal maximum divided by \(d\) tends to \(q\sin(\pi/q)/\pi\). Indeed for \(1\le j\le n/2\) the normalized tail is at most \(n/(2dj)\), and for fixed \(j\), \(|\sin(jx)|\le j|\sin x|\) gives the limiting maximum at one. Yet \(\operatorname{tr}A^q=qd\) on \(I(qd,d)\) and zero on \(I(qd+1,d)\), since only \(q\) jumps all equal to \(d\) can return in the first graph. A blanket spectral impossibility claim would be false. Cubic PSD, indefinite quartic, zero-diagonal sextic and the verified restricted `FENCHEL-EXACT` splittings have specific matrix hypotheses. They do not produce the missing entrywise walk certificate.

The catalog's `AdditiveStructure` supplies the VT and Cayley result, with subgroup structure on the Cayley side. The basic shell bound is \(w_v+w(O_v)+w(I_v)+(q-2)\kappa_{1,w}\le w(V)\) when the root has a predecessor and the intervening balls are separable. B1's \(F^{+q}=V\) and \(w(V\setminus F^+)<(q-1)\kappa_{1,w}\) require **all-set strict shell contraction**. A CH failure alone gives singleton load inequalities. One cannot import that stronger hypothesis, nor assume minimum indegree \(r\). Even a directed cycle with one extra forward distance-two chord has singleton minimum atoms only at ordinary vertices, leaving the chord tail uncovered (order at least five). Neon 10's absorbing tube and cloning restore degree on the last shell when the two-step excess is controlled and first layers have sinks. Cyclic first layers and excess concentrated on the selected orbit are genuine gaps in those hypotheses.

## II. The exact interfaces DATG needs

### The additive-error distinction

[Shen (2000), publisher abstract](https://www.sciencedirect.com/science/article/pii/S0012365X99003234) gives
\(g\le\max\{\lceil n/r\rceil,2r-2\}\) for positive minimum outdegree. Hence \(n\ge2r^2-3r+1\) suffices, and so does \(q\ge2r-2\) for CH(\(q\)). The variable squared here is the **degree**. [Shen (2002)](https://doi.org/10.1007/s003730200048) concerns a **girth** error. The historical \(2500,304,73\) for Chvátal–Szemerédi, Nishimura and Shen are also recorded in the [introduction of Arendacz–Grzesik–Kuc–Sikora](https://hexagonmath.org/pdf/2612.04042v1#page=1) and [Ai–Gutin–Hao–Liu](https://arxiv.org/pdf/2612.37087#page=1). Sullivan's [AIM survey](https://arxiv.org/abs/math/0605646) is a survey. [Liu](https://hexagonmath.org/2612.04285v2) reports \(g\le\lfloor n/r\rfloor+4\). The first preprint above, Theorem 1.1, reports \(g\le n/r+5/2\), including weighted open loads. These recent computer-assisted results are external claims, not assumptions in the strikes.

Algebraically \(g\le n/r+C_g\) gives \(n\ge(q+1-C_g)r\) when \(g>q\). Even \(C_g=1\) leaves the integer equality \(n=qr\), but a universal \(n\ge qr\) already suffices by A1. A bound \(r\le n/q+C(q)\), with \(C(q)\) independent of order, **already implies exact CH**. There is no further constant-removal problem. The same holds for \(o(n)\) error at a fixed \(q\).

### Couplings and proposed reusable engines

| Priority | Existing DATG components and mathematical interface | New Core content proposed here |
|---|---|---|
| 21 | `DPCG`, `SpectralPerron`, `TracialSOS`, `SpectralGap`. Work with a signed load matrix and positive orthant, retaining its row and column witnesses. Use the spectral gap only where regularity is present. | For any square real matrix \(L\), strict positivity \(Lz>0,z\ge0\), minimality on principal supports, inverse positivity, rank-one loss and nonnegative matrix losses. Exact statements and proofs in A2. |
| 22 | `CutFlow`, `MatroidIntersection`, `DiscreteConvexity`, `AdditiveStructure`, `FlagSOS`. Find disjoint dense blocks via link data. Enforce short paths by deterministic composition, then recover cyclic intervals by a sumset equality. | Finite measured relations with two laws, large-neighborhood composition, interval sumset equality and extension of a partial partition. The general lemmas are in A3. A fractional assignment needs a separate integrality or uncrossing proof. |
| 23 | `GaloisResidual`, `CyclePacking`, `Coverage`, `DPCG` and `EntropicLLL`. Couple deletion and boundary replacement to the actual column loads. Use entropy only for additional simultaneous path information. | Nonnegative replacement on a retained shore, its exact packing dual below, and support reduction for families of relations. Keep residual fixedness and maximality as separate predicates. |

In particular, let \(M\ge0,\ V=K\sqcup F,\ K\ne\varnothing\), and \(w\ge0\) with \(Mw>w(V)\mathbf1\). A replacement \(z\ge0\) on \(K\) with
\[
 M_{KK}z\ge M_{KF}w_F,\qquad \mathbf1^\top z\le w(F)
\]
leaves \(w_K+z\) strictly violating the same normalized bound on \(M_{KK}\). This follows by adding \(M_{KK}w_K\). With a positive diagonal, the minimum replacement cost is finite and equals
\[
 \max\{\lambda^\top M_{KF}w_F:\lambda\ge0,\ M_{KK}^{\top}\lambda\le\mathbf1\}
\]
by finite LP duality (the Core `TotalUnimodularity` strong-duality interface does not require this particular matrix to be TU). Every proper shore in a smallest failure must have cost **strictly larger** than \(w(F)\). For a singleton deleted vertex, moving its mass to a common successor of all retained parents suffices. More generally if an internal cycle \(C\) has no exterior double receiver, every outside column can be moved to the cyclic successor of its sole parent, or anywhere if it has no parent. Hence, in a smallest failure, the forward closure in \(G-C\) of vertices receiving at least two arcs from \(C\) must fill \(G-C\). Otherwise retain \(C\) and that closure and apply the same argument. Transposition gives the reverse statement by A2. This is a non-VT cut condition with no averaging over roots.

`LucchesiYounger` and `TotalUnimodularity` become relevant if a proposed receiving system really uncrosses to signed cuts. `BlossomMatching` is appropriate for a proved two-endpoint assignment with odd-set constraints. `DirectedTreewidth` could glue bounded interfaces, `PlanarDuality` needs an actual embedding, `HoleRotation` could organize exchanges on a specified orbit, and `CombinatorialNullstellensatz` needs an explicit nonzero coefficient. None supplies a general CH hypothesis for free. The signs in a shell difference do not make it a matroid rank or an \(M^\natural\)-convex objective. A directed regularity lemma alone would discard precisely the exceptional vertices A3 has to place.

## III. Live strikes

### Strike A. From an exact threshold to a reducible weighted support

#### A1. Amplification lemma

For fixed \(q\), the universal finite CH statement, its version with any \(o(n)\) degree error, and the following weighted assertion are equivalent.
\[
  \forall G\in QFree(q),\ \forall w\ge0,\quad
  \exists x:\quad w_x+q\,w(O_x)\le w(V). \tag{1}
\]

**Proof.** Weighted implies ordinary by \(w=\mathbf1\). If \(qr\ge n\), replace every vertex by \(I(qt+1,t)\), putting all cross-arcs prescribed by the base. A short cycle wholly in a fibre is impossible by the jump bound. A cycle using cross-arcs projects, after internal steps are dropped, to a nonempty closed base walk of no greater length. The new degree minus order divided by \(q\) is
\((qt+1)(r-n/q)+t\ge t\), a positive linear fraction of the new order as \(t\to\infty\). This refutes any sublinear allowance.

Finally a strict weighted failure remains strict under small perturbations, so use positive integers \(a_x\) by rational approximation and scaling. Substitute \(I(qLa_x+1,La_x)\). The resulting order is \(qL\sum a_x+n\), and the degree in fibre \(x\) is \(La_x+qL\sum_{y\in O_x}a_y+|O_x|\). The integer strict margin is at least one, so \(qL\ge n\) gives \(qr'\ge n'\). This proves all implications. Independent clones alone would lose the diagonal term. \(\square\)

#### A2. A signed inverse and exact loss tests

Put \(M=I+qA,\ N=M-J\), where \(J\) is all ones. **CH(\(q\)) is equivalent to the absence of an invertible \(N\) with \(N^{-1}\ge0\) entrywise among all \(QFree(q)\) digraphs.** In the forward search one may require saturation and both open-neighborhood families to be inclusion antichains. Alternatively one may require the arc-critical inequalities below. These are different extremal choices.

**Proof.** More generally, suppose \(Lw>0,w\ge0\) and no proper nonempty principal restriction admits such a vector. Then \(w>0\) by restriction. If \(Lh\ge0\) with some \(h_i<0\), set \(t=\min_{h_i<0}w_i/(-h_i)\). Now \(w+th\ge0\) is on the boundary, has strictly positive image and can be restricted to its nonempty support, a contradiction. Applying this to both signs of a kernel vector gives invertibility, and applying it to the preimages of the unit vectors gives \(B=L^{-1}\ge0\). Conversely \(B\mathbf1>0\) has strictly positive image. Apply this to an order-minimal weighted failure of (1). The two vectors \(u=B\mathbf1,\ v=B^\top\mathbf1\) are positive of common total \(T\) and satisfy
\[
 Mu=(T+1)\mathbf1,\qquad M^\top v=(T+1)\mathbf1. \tag{2}
\]
Thus one has a reverse violation as well. Any legal arc extension still violates (1), so saturating at fixed order preserves the conclusion. If \(I_x\subseteq I_y\) for distinct \(x,y\), move all mass of \(x\) to \(y\) and delete \(x\). Every remaining row keeps its load or gains. This contradicts minimality. Apply the same reasoning in the reverse graph for the other antichain. \(\square\)

For this matrix \(N\), cofactors give
\(\operatorname{adj}N\equiv(1-n)I+J\pmod q\), by evaluating the adjugate at \(I-J\) (for \(n\ge2\) multiply by \(I-J\), whose determinant is \(1-n\)). Thus **all off-diagonal entries** of an entrywise nonnegative inverse are strictly positive.

**Exact loss law.** For any \(L\) with inverse \(B\ge0\) and any \(D\ge0\),
\[
 \exists z\ge0:\ (L-D)z>0\quad\Longleftrightarrow\quad \rho(BD)<1.
\]
Indeed \(z>BDz\) by multiplication by \(B\), whose rows are nonzero. In the maximum norm scaled by \(z>0\) this is a strict contraction. Conversely the convergent series \(\sum_{k\ge0}(BD)^kB\mathbf1\) is a nonnegative solution with image \(\mathbf1\) under \(L-D\). For \(D=t e_i e_j^\top\) the condition is \(t B_{ji}<1\), also obtained directly from
\(z=B\mathbf1+t(B\mathbf1)_j B e_i/(1-tB_{ji})\).
At or above threshold the nonzero nonnegative row \(e_j^\top B\) separates, since its product with \(L-D\) is \((1-tB_{ji})e_j^\top\).

Minimize arc count *after* support size. Each arc \(i\to j\) now satisfies \(qB_{ji}\ge1\). Writing \(e=|E|\), taking the trace of \(NB=I\) gives
\[
 e\le q\operatorname{tr}(AB)=n+T-\operatorname{tr}B.
\]
If \(N\mathbf1\ge\mathbf1\), then \(B\mathbf1\le\mathbf1\) and \(e\le2n\). Likewise for \(N^\top\mathbf1\ge\mathbf1\). For instance a smallest, sparsest weighted failure cannot also be out-regular of degree at least three with \(qr\ge n\). This does **not** exclude arbitrary regular failures, since minimization can destroy the degree condition. A test of the full matrix alone also misses smaller supports, as the verifier's directed \(q\)-cycle plus an isolate illustrates.

#### A3. Exact two-weight cleanup around every fixed outer interval

Here is the positive structural strike. Its conclusion concerns **every vertex and every arc**, including those of arbitrarily small weight.

**Theorem.** Fix \(q\ge3,d\ge1,\ m=qd+1,\ \eta=1/(64qm)\). Take \(QFree(q)\) and two weights \(w,p\) of total \(m\) each. Suppose

1. \(w_x+q w(O_x)\ge m-1/32\) and \(p_x+q p(I_x)\ge m-1/32\) for all \(x\).
2. There are disjoint cores \(K_i,\ i\in\mathbb Z_m\). For **each** law \(\mu=w,p\), every core has mass in \([1-\eta,1+\eta]\), and the uncovered set has mass at most \(\eta\).
3. For every prescribed link \(i\to j\) of \(I(m,d)\), every \(u\in K_i,\ v\in K_j\) and both laws,
\[
 \mu(K_j\setminus O_u)\le\eta,\qquad \mu(K_i\setminus I_v)\le\eta.
\]
4. Only for \(q=3\), require \(\sum_{x\in K_i}(w_x-p_x)_+\le1/16\) for each \(i\).

Then there is a partition \(V=\bigsqcup V_i,\ K_i\subseteq V_i\), with **all cross-arcs** following \(I(m,d)\). Neither the uncovered set nor the internal graphs are assumed acyclic. No atom-size assumption is needed.

**Lemma on composing links.** Along any prescribed path of length \(s\ge2\) between cores one can connect arbitrary endpoints by a walk of length \(s\). For two links the two permitted subsets in the middle core intersect, since \(1-\eta>2\eta\). For longer paths choose one next vertex and induct. For length one a fixed starting vertex hits any target subset of mass \(>\eta\), and similarly for a fixed endpoint and a large starting set. An index displacement \(1\le t\le kd\) can be written as a sum of \(\lceil t/d\rceil\le k\) permitted jumps by taking steps of size \(d\) followed by the positive remainder when needed.

**Proof of the theorem.** Call \(x\) light if both its weights are at most \(\eta\). Every other vertex is in a core and keeps its label. For light \(x\) record
\[
 J_x=\{j:w(O_x\cap K_j)>\eta\},\qquad
 P_x=\{i:p(I_x\cap K_i)>\eta\}.
\]
Each has size at least \(d+1\). Indeed either neighborhood has mass at least \(d+(31/32-\eta)/q\) in its own law. With at most \(d\) visible classes it would have at most \(d+(m+1)\eta\), even including uncovered mass. Furthermore
\[
 i\in P_x,\ j\in J_x\quad\Longrightarrow\quad
 (i-j)\bmod m\notin [1,(q-2)d]. \tag{3}
\]
Otherwise connect an out-neighbor to an in-neighbor by at most \(q-2\) links, using the lemma (also for one link). This closes a forbidden walk.

For a nonempty cyclic set \(J\), the sum \(J+[1,L]\) covers \(|J|+\sum_b\min(b,L-1)\) positions where \(b\) runs over gap lengths of \(J\). Translate by one and extend each run into its following gap. If the sumset is proper this gives at least \(|J|+L-1\), with equality for \(L>1\) only for one run, since some gap exceeds \(L-1\). Take \(L=(q-2)d\). Its complement must contain \(P_x\). Hence
\[
 m\ge |P_x|+|J_x|+L-1\ge 2(d+1)+(q-2)d-1=m .
\]
Thus both sizes are \(d+1\), and for \(L>1\) there is a unique label \(a\) such that
\[
 J_x=[a,a+d],\qquad P_x=[a-d,a] \pmod m. \tag{4}
\]
The complement calculation uses the full interval of forbidden differences. When \(L=1\), \(q=3,d=1\), the only extra possibility is \(J_x=P_x\) an antipodal pair. On each class the two neighborhoods are disjoint by digon-freeness, so their combined \(w\)-out and \(p\)-in mass there is at most \(1+\eta+1/16\). The two visible classes cannot accommodate both required loads, even allowing \((m+1)\eta\) per side for invisible and uncovered mass. Explicitly \(2[1+(31/32-\eta)/3-(m+1)\eta]>2(1+\eta+1/16)\). This proves (4) also in that case.

Each visible piece has mass at least
\[
 h=15/(16q)
 \quad\text{since}\quad (31/32-\eta)/q-(m+1)\eta\ge h.
\]
Subtract the other \(d\) visible classes and all small remainders. A light core member in \(K_i\) sees all \(d\) prescribed next classes and receives from all \(d\) previous ones, by the link bounds. The two inclusions in (4) pin \(a=i\). Use (4) for every light vertex.

Suppose an illegal cross-arc runs from label \(a\) at \(x\) to label \(b\) at \(y\), so \(t=(a-b)\bmod m\in[1,(q-1)d]\).

* If both are heavy, the return from \(b\) to \(a\) takes at most \(q-1\) links. At length one a missing arc is impossible since a heavy endpoint alone exceeds the missing-mass budget in one of the laws. For longer paths use the lemma.
* If only \(x\) is light, some \(i\in P_x\) has displacement from \(b\) in \([1,(q-2)d]\), since \([t-d,t]\) intersects this range. Join \(y\) to a predecessor of \(x\). If only \(y\) is light, use \(j\in J_y\) with displacement from \(j\) to \(a\) in that same range. Either walk closes within \(q\).
* If both are light and \(q\ge4\), the differences \(i-j\), \(i\in P_x,j\in J_y\), include the integer interval \([t-2d,t]\) modulo \(m\). It intersects \([1,(q-3)d]\). A path of at most \(q-3\) links from an out-neighbor of \(y\) to an in-neighbor of \(x\) closes the walk.
* If both are light and \(q=3\), then \(O_y\cap I_x=\varnothing\). For \(1\le t<2d\), \(P_x,J_y\) overlap in at least two indices. A useful way to count is to assign a deficit \(1+\eta-\text{piece mass}\) to each visible piece. Each list has total deficit at most \(1+\eta-h\), using the same subtraction that gave \(h\). Each shared index costs at least \(1+\eta-1/16\) in combined deficit by disjointness and hypothesis 4. Two such costs exceed the available total. At \(t=2d\) the unique shared index is \(b+d=a-d\), different from both own labels. At any light vertex the own-class out and in pieces sum to at most \(1+\eta+1/16\), each being at least \(h\). Thus the own piece consumes deficit at least \(h-1/16\), leaving every other piece of mass at least \(2h-1/16\). Two such pieces on the shared index exceed \(1+\eta+1/16\), since \(4h>1+\eta+3/16\). This is impossible.

All cases contradict \(QFree(q)\) or the mass bounds. This proves the partition theorem. \(\square\)

**Exact closure.** If each \(G[V_i]\) satisfies (1) for its restricted \(w\), some vertex there has global load at most \(W_i+q\sum_{j=1}^d W_{i+j}\), where \(W_i=w(V_i)\). These \(m\) upper bounds have mean \(w(V)\), so (1) follows. This also proves the unweighted conclusion directly with unit weights on the resulting partition if the inner graphs satisfy ordinary CH. In an order-minimal weighted failure, rescale (2) by \(m/T\). Hypothesis 1 holds strictly even without the allowance. All parts are nonempty and proper, so minimality proves the inner assertions. Consequently **no such pair of optimal laws in a minimal failure admits these cores**. This is the direction of the reduction. Inner CH was not assumed to prove cleanup itself.

**How to find cores from a weaker estimate.** Here is a sufficient averaged condition. Start with a partition \(D_i\) with masses within \(\eta/2\) of one for both laws. Set \(\nu=w+p\). If
\[
 \sum_{i\to j}\sum_{x\in D_i}\nu_x\,\nu(D_j\setminus O_x)\le\eta^2/8,
\]
discard every vertex with outgoing or incoming missing \(\nu\)-mass above \(\eta\) on any prescribed link. Each directional sum charges at most \(\eta/8\) discarded \(\nu\)-mass, by reversing the double count for the incoming sum. What remains satisfies 2–3, and 4 descends from the same condition on \(D_i\). Thus the theorem genuinely cleans a neighborhood in weighted edit distance for each fixed \(q,d\). No uniform radius as \(d\to\infty\) is asserted.

**Sharp failure of simply dropping the triangle guard.** A strongly connected nine-vertex example realizes the antipodal possibility, even with perfect joins and positive weights approaching the load threshold. Take four cores \(K_i=\{B_i,A_i\}\) with \(B_i\to A_i\) and all arcs to the next core. Add \(x\to A_0,A_2\) and \(B_0,B_2\to x\), with no other arcs at \(x\). Cycles avoiding \(x\) need four cross-steps. A triangle through \(x\) would need an arc from an even \(A\) to an even \(B\), which does not exist. The outer cycle joins make the graph strong. For \(0\le e\le1/1024\) take
\[
 w_x=p_x=e,\qquad w(A_i)=p(B_i)=1-5e/4,\qquad w(B_i)=p(A_i)=e .
\]
Both totals are four. Each core has mass \(1-e/4\), the uncovered mass is \(e\le\eta\), and the minimum of each load system is \(4-2e\) (at \(A_i\) in the forward system, \(B_i\) in the reverse). At \(x\) both visible lists are \(\{0,2\}\), so no label preserving the cores can work. The discrepancy is \(1-9e/4\). Thus a two-law argument based only on the first three hypotheses really fails at \(q=3\). This does not prove \(1/16\) optimal or address equal loads at every row.

**Why one template cannot suffice.** The broad lexicographic extremizer phenomenon for triangles is already in [Razborov, introduction and §2](https://arxiv.org/pdf/1107.2247). A quantitative check is instructive. Let \(t_4=\operatorname{tr}(A^4)/n^4\). For \(I(3d+1,d)\), four jump deficits from \(d\) sum to \(d-1\), giving \(t_4=\binom{d+2}{3}/(3d+1)^3\to1/162\). For the \(k\)-fold lexicographic powers of \(I(7,2)\), all degrees are \((7^k-1)/3\). A four-step return either stays inside one fibre or takes four external steps, so \(t_4(k)=4/343+t_4(k-1)/343\to2/171\). A balanced complete outer \(C_4\) already contributes \(1/64\), regardless of interiors. Changing one arc changes the count by at most \(4n^2\). These distinct limits separate tight powers by \(\Omega(n^2)\) edits from a single interval and from balanced complete outer \(C_4\) blow-ups. They are fully compatible with A3 at \(d=2\). An unrestricted claim allowing a single giant arbitrary fibre would be vacuous.

### Strike B. Killing universal fixed-point extraction

Let \(G\subseteq H\) on the same vertices, both \(QFree(q)\). With closed rows \(D_i=\{i\}\cup O_i^H\), write
\[
 R_i=\bigcap_{u\in\{i\}\cup I_i^G}D_u,\qquad
 \{i\}\cup O_i^{F_G(H)}=R_i^{+G}.
\]
The residual is a relation of sets. It is not edge subtraction. The proposed assertion is that \(F_G(H)=H\) implies there is an \(i\) with
\[
 \sum_{j=2}^q b_j(R_i)\ge(q-1)b_1(R_i). \tag{5}
\]

#### B1. All rows can fail by an arbitrarily large factor

**Proposition.** For every \(q\ge3\), the infimum of the maximum row ratio in (5), over fixed pairs with positive first boundaries, is zero. This holds with unit weights and both graphs strongly connected and circulant.

**Proof.** Take \(d,t\ge1,\ L=t(d+2)+d,\ n>qL\). On \(\mathbb Z_n\) set
\[
 G=I(n,d),\quad U=\{j(d+2):0\le j\le t\},\quad
 S=U+[0,d],\quad O_i^H=i+(S\setminus\{0\}).
\]
All jumps are positive and at most \(L\), so no short return is possible, and both contain the unit cycle. The residual condition for displacement \(x\) is \(x+[0,d]\subseteq S\). The \(t+1\) runs have length \(d+1\) separated by single holes and a longer final gap. Thus \(R_i=i+U\), and \(R_i^+=i+S=D_i\). At the next step the \(t\) single holes fill and the final run advances by \(d\). Subsequent steps advance by \(d\) without wraparound, since \(t(d+2)+qd\le qL<n\). The shells have sizes
\[
 ((t+1)d,\ t+d,\ \underbrace{d,\ldots,d}_{q-2}).
\]
The ratio is \([t+(q-1)d]/[(q-1)(t+1)d]\), strictly below one and tending to zero for \(t=d\to\infty\). \(\square\)

For \(q=3,d=t=1,n=13\) this is just \(G=C_{13}\), \(H\) with jumps \(1,3,4\), \(R_i=i+\{0,3\}\), shells \(2,2,1\). Ordinary singleton SNC holds with equality. The fixed set is the source of the loss. In particular **no choice of probability on these residual rows**, even chosen after seeing all rows, repairs (5).

#### B2. Maximal initialization does not repair the algorithm

**Proposition.** For each \(q\ge3\) put \(n=7(q-1)+2\) and keep \(G=C_n\). The extension \(H_0\) with jumps \(1,3,4,7\) is arc-maximal \(QFree(q)\). In one step it reaches the bad fixed point \(H\) with jumps \(1,3,4\). Both initial and terminal residual rows violate (5).

**Proof.** Write \(S_0=\{0,1,3,4,7\}\) and \(E=7-S_0=\{0,3,4,6,7\}\). For each \(k\ge2\) the integer sumset \(kE=[0,7k]\setminus\{1,2,5\}\). Direct addition proves the base. The old sumset and its translate by seven cover the entire next range except these same three unattainable low values. Thus
\[
 (q-1)S_0=[0,n-2]\setminus\{n-3,n-4,n-7\}.
\]
Negating modulo \(n\) gives exactly the complement of the four open jumps, including zero. Hence every missing nonloop arc would have a reverse path of length at most \(q-1\), and no present arc has one. This certifies maximality and girth for arbitrary single-arc additions, including noncirculant ones. Intersecting \(S_0\) and \(S_0-1\) gives \(\{0,3\}\), the same intersection as for \(S_0\setminus\{7\}\). Thus \(F_G(H_0)=H=F_G(H)\). The shells are \(2,2,1,\ldots,1\). Here \(H\) is **not maximal**, since \(H_0\) strictly contains it. \(\square\)

**High-degree non-VT version.** Replace each index \(i\) by a class \(X_i\) with \(4s\le |X_i|\le5s\), \(s\ge1\), independent in \(G\) and transitively ordered in both extensions. Use complete joins as above. Projection preserves forbidden girth. Transitive interiors are saturated and each missing cross-arc has the lifted reverse path, so the initial extension is still maximal. For \(v\in X_i\) its residual consists of the suffix from \(v\) in \(X_i\) and all of \(X_{i+3}\), in both extensions. The first two shells are \(X_{i+1}\cup X_{i+4}\) and \(X_{i+2}\cup X_{i+5}\). Shell \(j\ge3\) is \(X_{i+j+3}\). The left side of (5) is at most \(5qs<8(q-1)s\), while the right side is at least \(8(q-1)s\). Unequal sizes give unequal degrees in the strongly connected base, with minimum at least \(4s\).

#### B3. What survives maximality

**A positive guard.** If \(G=C_n\) and \(H\) is simultaneously fixed and maximal, every row has all \(q\) unweighted shell sizes equal, and (5) holds at some row for every weight. This proof does not assume that \(H\) is circulant.

**Proof.** Work in cyclic order. \(R_i=D_{i-1}\cap D_i\) and \(D_i=R_i\cup(R_i+1)\). Each \(D_i\) is proper since the predecessor cannot be an out-neighbor. Every run start of \(D_i\) must belong to \(R_i\), hence lies in an old run of \(D_{i-1}\). From that start the new run must contain the entire remaining old suffix and the next point, since each shared point forces its successor. No two new starts are in the same old run, so the number of runs is nonincreasing, hence constant around the cycle. Each old run therefore supplies exactly one start. A new run cannot continue past the first point after its old endpoint. A second exterior point in a gap of size at least two could not be supplied by \(R_i\), and entering the next old run would merge its forced suffix with the present run. Thus the endpoint set \(E_i\) is \(E_{i-1}+1\), and \(D_i\setminus R_i=E_i\).

Use Boolean composition in traversal order, \(C\) the closed unit-step relation, \(D\) the closed \(H\)-relation. Every newly acquired point is an endpoint and survives in the next row, so \(D_i=R_i\cup R_{i+1}\). Thus \(D=RC=CR\). Now \(D^{q-1}=C^{q-1}R^{q-1}\), whose columns are unions of intervals of length \(q\). Maximality and girth say the complement of \(D_i\) is column \(i\) of \(D^{q-1}\) with \(i\) removed. The removed point is a run endpoint, since \(i+1\in D_i\) cannot reach \(i\) in at most \(q-1\) steps. Every hole therefore has length at least \(q-1\). Shell one is \(E_i\), and shell \(j\) is \(E_i+(j-1)\) for \(2\le j\le q\). Each shell has the same size, and \(E_i=E_0+i\) gives identical total weighted mass over all roots for every shell. Summing proves the weighted existence claim. \(\square\)

For \(G=I(n,d)\) and a **circulant** maximal fixed \(H\) the same conclusion holds with \(d\) points per run per shell. Indeed its closed jump set \(S\) is a union of runs of length at least \(d+1\) by fixedness. The residual erodes exactly the last \(d\) positions of each run. Every point of \((q-1)S\) belongs to a sum of \(q-1\) such intervals and hence to a run of length at least \((q-1)d+1\) (or the full circle, impossible by girth). Negation and removal of the endpoint zero leave holes of length at least \((q-1)d\). Translation gives the weighted conclusion as before.

**Exact difficulty of a different guard.** On a saturated \(G=H\) with incomparable open in-neighborhoods, \(R_x=\{x\}\), since a residual \(y\ne x\) would receive all predecessors of \(x\). Every arc \(x\to y\) lies on a \((q+1)\)-cycle. Choose \(z\to x\) with \(z\nrightarrow y\). There is a return \(y\leadsto z\) of length at most \(q-1\) by saturation, and adjoining \(z\to x\to y\) forces length exactly \(q+1\). Every missing arc also has a short reverse path, so the diameter is at most \(q\). Consequently the slack in (5) is exactly
\[
 w(V)-w_x-qw(O_x).
\]
By A1–A2, weighted extraction on **just this subclass** is equivalent to full CH at that cutoff. Including all maximal fixed pairs would be at least as hard. B2 does not refute that stronger-guard question. No result here disproves singleton SNC, the all-subset shell reduction, or CH.

### Additional checks on the proposed couplings

**A quantitative triangle restriction.** In A2 at \(q=3\), the two unnormalized solutions must have \(\|v-u\|_1\ge2\). To see this, put \(P=2N+N^\top\). For any \(y\ge0\), \((Py)_i/3\) is the weight of \(O_i\) minus the weight of vertices nonadjacent to \(i\). The latter contain the second shell, by triangle-freeness. The catalog's real-weighted second-neighborhood theorem in `GaloisResidual` therefore gives \(\min_i(Py)_i\le0\). Finite minimax in `DPCG` supplies a probability \(x\) with \(P^\top x\le0\). Put \(\beta=Nx\). Then \(v^\top\beta=1\) by (2), and \(u^\top\beta\le-2\) by multiplying \(2N^\top x+Nx\le0\) by \(u^\top\). Since \(-1\le\beta_i\le2\) and \(u,v\) have the same mass,
\[
 3\le(v-u)^\top\beta\le(3/2)\|v-u\|_1 .
\]
This excludes balanced inverse witnesses, but after normalization the separation is only \(2/T\). A3's triangle discrepancy condition is not a consequence of this lower bound.

**A cofactor shortcut fails.** One might hope every nonsingular saturated bilateral antichain has a negative inverse entry opposite an arc. At \(q=5\) the following nine open rows, encoded as integers with bit \(j\) representing head \(j\), refute it.
\[
 (18,4,8,144,32,64,130,256,1).
\]
Explicitly these are \(\{1,4\},\{2\},\{3\},\{4,7\},\{5\},\{6\},\{1,7\},\{8\},\{0\}\). The verifier checks all reverse distances for saturation, both antichains and the integer adjugate product. It gives \(\det N=-1122448\), \(B_{00}=-231/4526\), yet \(\{B_{ji}:i\to j\}=\{691/9052,443/4526\}\). This is a finite exact refutation. The graph itself fails inverse positivity.

Even the **union of the diagonal and the reverse arcs** is insufficient. Take the circulant on 12 vertices with jumps \(1,3,7\) and \(q=3\). Its closed two-step displacements are \(0,1,2,3,4,6,7,8,10\), exactly the complement of \(-\{1,3,7\}\). This proves saturation and forbidden girth. Distinct translates give the two antichains. The determinant is \(12544000\), and row zero of its adjugate, in cyclic order, is
\[
 (123200,-1064000,-728000,-2273600,-728000,280000,
 -1131200,-1064000,-728000,1489600,-728000,280000).
\]
The circulant shifts and the adjugate product verify this directly. Indices \(0,11,9,5\) are all positive, whereas index one is negative.

## IV. Ranked action plan

These rankings are mathematical judgments. Formalizability refers to the proved components on the pinned Lean 4.35 toolchain. There is no credible estimate for a proof of the open step.

| Rank and scope | Precise next objective and viability | First general result to formalize | One falsifiable test before formalizing the proposed extension | Reuse |
|---|---|---|---|---|
| **1. Signed support and replacement, all \(q\)** | For saturated bilateral antichains, derive a negative entry of the inverse or a kernel using forbidden return paths and cuts. At \(q=3\) use the simultaneous separator \(P^\top x\le0\). Best exact leverage, high mathematical risk. | **21**. Principal-support descent and rank-one loss look straightforward to moderate. Add **23** for the replacement LP. | Search for a nonsingular saturated bilateral antichain with \(B_{ii},B_{ij},B_{ji}\ge0\) at every arc \(i\to j\), but a negative entry on a missing pair. This would kill the local sign conjecture. Require all diagonal entries as well. Extend the finite screen below to noncirculant supports. | ES-QK minimax supports and fractional Tuza covering. Woodall capacity loss and LP duality. |
| **2. Interval cleanup plus a structural alternative** | Prove that a putative failure either has a replaceable shore, satisfies A3, or has a quantitatively detectable obstruction that forces a small-load row. The cleanup is proved. Global detection is the hardest step and an interval-only uniqueness claim is implausible. | **22**. Finite relation composition and the gap-count lemma look moderate. The full two-law partition proof is longer. | At \(q=3\), search for an antipodal light vertex with **positive laws and exact load four at every vertex in both directions** on four cores satisfying 2–3. The nine-vertex example already kills the test with only approximate lower bounds. A hit at equality would rule out that repair. | NL and ES-QK partition gluing, Woodall interface assignments, and Tuza local conflicts. |
| **3. Weighted cuts at several radii, all \(q\)** | In the spirit of the recent girth preprints, retain the actual parent sets in successive layers and build smaller graphs preserving the load. In the simplest case require a shore of cost \(\le w(F)\) in §II. A universal sublinear **degree** loss suffices. Low confidence for exactness from layer sizes alone. | **23**. Finite cut accounting and its LP dual look moderate. A proof that a walk-shortening construction preserves the required girth is target-specific and difficult. | On \(I(qd+1,d)\), compute the minimum replacement cost for **every proper forward-ball deletion** at uniform load. For example on \(C_{q+1}\), deleting one vertex costs \(q\) at its sole surviving parent, compared with deleted mass one. Any proposed universal non-strict ball replacement must explicitly handle equality or use shortcuts. | Woodall transshipment, Tuza weighted cover replacement and ES-QK boundary contraction. |

The first campaign should be tested on dense, irregular saturated graphs as well as equality constructions. Searching only for positive full inverses in genuine \(QFree(q)\) graphs is already a search for a CH counterexample. Stronger auxiliary predictions permit useful refutations without solving CH. Do not formalize the unconditional fixed-point selector, a single-template classification or a supposed progression from degree error \(+1\) to \(+0\).

## Exact verification ledger

The two deliverables are this report and [verify_astra118.py](verify_astra118.py). Python uses the standard library only. Bit masks encode sets, integer cross-products verify adjugates and `Fraction` handles rational masses. The tests are finite, deterministic checks. They do not establish a universal conjecture or certify the external preprints.

| Block | Replayed scope and outcome |
|---|---|
| Background and amplification | Explicit six- and 25-vertex witnesses, strict support count on odd cycles, exact jump traces for \(3\le q\le9,\ 1\le d\le6\), two-level \(I(7,2)\) return count and finite amplification controls. |
| B1–B2 | 35 sparse fixed pairs and 14 maximal-start cases, including transitive extensions over unequal independent classes. All predicted rows fail. For each \(q=3,\ldots,9\) the code verifies the sumset induction through \(q-1\), maximality, actual intersections, the next two iterates and all shells. |
| B3 | Exhaustive cyclic closed jump sets containing jump one for \(4\le n\le14,\ 3\le q\le\min(6,n-1)\), all eligible base degrees. 51 saturated pairs, 24 fixed pairs, exact shell equality. The separate unrestricted completion search over the unit cycle at \(n=5,6,7,\ q=3\) yielded zero **additional noncirculant** maximal fixed cases. The noncirculant generality rests on the proof. |
| A2 | All 4,165 labeled loopless digraphs of orders one through four at \(q=3\), including digons, plus 30 controls at \(3\le q\le12\). Of these 4,195 matrices, 560 were singular, 3,622 had a negative inverse entry and 13 had a nonnegative inverse. None of the latter was \(QFree(q)\). Tests included rank-one costs below, at and above threshold and the nine-vertex sign refutation. |
| Sign screen | All cyclic jump sets containing one with \(3\le q\le6,\ q+1\le n\le25,\ 1\le d\le\min(6,\lfloor(n-1)/q\rfloor)\), restricted to saturated graphs with distinct rows. Of 470 cases, 409 were invertible. Each of these had a negative entry on the diagonal or in one of the two directions of an adjacent pair. This is evidence only. All these graphs already satisfy CH by transitivity. |
| A3 | 465,452 minimum-size out-profiles and 270 illegal offsets for \(3\le q\le8,\ 1\le d\le4\). Exactly two antipodal index sets. 72 successful graph-level cases, including unequal tight fibres, light independent twins with missing arcs, and deliberately misassigned vertices removed by the averaged link test. All expected labels recovered. Controls rejected 24 wrong join systems, 24 low-load systems and the antipodal example at three discrepancy levels. |
| Adversarial replay | 27 named cases including \(I(qd+1,d)\), \(C_4\) powers through depth three, \(C_4\) with transitive fibres of sizes 2, 4 and 7, \(G_6,H_6,G_{25}\), plus 180 seeded strongly connected bases with random greedy maximal completions for \(q=3,\ldots,7\). Among 207 cases, 186 bases had unequal outdegrees, 195 iterations reached fixed points and 12 entered longer periods. No sampled fixed point failed at the tested skew weights. This misses the entire explicit bad family. There were 2,549 successful dominance transfers, 21 saturated in-antichain checks and 1,242 full or sampled induced inverse tests. Of 414 proposed uniform core screens, 18 passed, 338 failed mass and 58 failed load. Inapplicable cases are not counted as successful cleanups. |

The following command ran the requested audit.

```sh
python3 -u -B -W error /mnt/c/Users/briel/code/datg/tools/audit_zero_float.py /mnt/c/Users/briel/code/datg/studies/targets/ch/astra118_datg_close_ch/verify_astra118.py
```

**PASS.** 11,488 AST nodes, zero floating or complex literals, zero raw division, standard library only, exit 0, zero warnings, zero `__pycache__`. No Lean or Git operations were performed.

