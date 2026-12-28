# Backward separators and continuous weight transfer in Directed Arithmetic Tensor Geometry

Astra 123 · CH · Mathematical proofs and Lean 4.35 blueprint

## Results and status

Let \(q\ge1\) be integral. Graphs are finite, loopless and simple, and have no positive closed walk of length at most \(q\). Write \(O(x)\) for the successors, \(w(S)=\sum_{x\in S}w(x)\), \(W=w(V)\), and assume \(w(x)\ge1,\ w(O(x))\ge\delta>0\). Order statements assume \(V\ne\varnothing\). The punctured forward ball \(H_j(x)\) uses lengths \(1,\ldots,j\), and \(H_0=\varnothing\). Write \(l=\lceil q/2\rceil,\ i=\lfloor q/2\rfloor\).

These are paper proofs. No new Lean declaration is claimed.

* **All real weights, all \(q\), full diagonal.** If \(\delta\le q\), then \(w(H_j(o))\ge j\delta\) for every root and every \(1\le j\le q\) with \(2(q-j+1)\ge\delta\). In particular
  \[
       W\ \ge\ q\delta+\frac{\sum_x w(x)^2}{W}\ \ge\ q\delta+1.
  \]
  Taking all weights equal to one gives \(n\ge qd+1\) with **zero finite cases**, including \(q=1\). The order bound is sharp. On \(\mathbb Z/(qd+1)\), the steps \(1,\ldots,d\) give degree \(d\), and any nonempty sum of at most \(q\) steps lies between one and \(qd\).
* **One unit farther.** For \(\delta\le q+1\), the same ball and second-moment bounds hold if there is no light cycle as defined below. This includes every out-prime graph. Without any structural hypothesis, **\(W\ge q\delta+1\) for \(\delta\le q+1\)**. This proof charges each light cycle and uses both half-radii. Out-prime radius two fails for every \(\delta>q+1\) when \(q\ge2\), including every integer \(d\ge q+2\) in unit weights.
* **A separate large-degree result.** For \(q\ge10^9,\ q\le\delta\le q^2/56\), absence of the specific closed layer traps in §6 implies half-radius growth and the second-moment bound. This improves the trap-free quadratic coefficient cited in the question. It gives no unconditional advance beyond the cited parabolic window.

The main step uses deterministic transfer **and changes incidences**. A path of length two certifies that the change preserves girth. No sampling, rounding, LP basis, or small-degree theorem is used in Sections 1–3. The script checks examples and arithmetic, including the independent constants in §6. General validity rests on the proofs.

### Where 83 came from

In the paper's unweighted three-regime sufficient test, take the third regime at \(q=d,\ c=d+3,\ e=d\) and shift \(-1\). The margin (target minus bill) is
\[
 d(d-1)-\left[\frac{d(d-1)}2-2d+
       11(2d-1)+\frac{2d(d-1)}9+\frac{693d}{250}\right].
\]
It is \(-1413/125\) at 82 and \(25829/2250\) at 83. This is a corner of the relaxed sufficient inequalities, with the paper's parity-uniform bound on \(j-1\). It need not describe realizable layers. Eleven reserved vertices, the chain multiplier two and the boundary charge remain in that computation even when the true local geometry is much more restrictive. Thus the old uniform test itself cannot simply be asserted at 82.

For a diagonal-only reading, skip all cycle charges. In a smallest failed prefix, choose a source \(c\) among at most \(q\) seed vertices. Full growth one radius earlier leaves mass less than \(\delta\) for predecessors of \(c\) through \(q-j+1\) steps. Every such layer after the first must contain two vertices. A sole entry permits the deletion and redirection in §2. This would require at least \(2(q-j+1)\) mass, giving the contradiction. The proof uses a **backward** layer to find an entry vertex through which every return path must pass. The original forward sampling bill never tests this condition.

## 1. The local obstruction

Use \(q\ge2,\ \delta\le q+1\) through §3. Put \(D=q+1\). For a directed \(D\)-cycle with vertex set \(T\), let \(B_T=O(T)\setminus T\), \(t=w(T)\), \(b=w(B_T)\). Call it **light** if
\[
                  \lambda_T=2\delta-t-b>0 .
\]
All cycles of this length are chordless, since an extra internal edge shortens the cycle. Write \(v_T=\delta-b\). Then
\[
  t\ge D,\quad v_T>t-\delta\ge0,\quad
  w(x)\ge v_T\ (x\in T),\quad v_T\le t/D .
\]
Each cycle predecessor has at most its successor and \(B_T\) available. In fact every cycle vertex sees **all** of \(B_T\). A successor weighs at most \(t-q\), and \(t-q+b<2\delta-q\le\delta+1\). Omitting a single external atom would violate the degree floor. This also proves row slack strictly below one. Every \(x\in T\) has weight strictly below two, since \(w(x)\le t-qv_T<\delta-(q-1)v_T\le2\) when \(v_T\ge1\), and \(w(x)\le t-q<\delta+v_T-q<2\) otherwise. Also \(b>0\), since \(b=0\) would give \(t\ge D\delta\). Thus \(T\) is a proper one-sided out-module. No light cycle exists for \(\delta\le q\), since \(t\ge q+v_T\) by singling out one successor. In general \(0<\lambda_T\le1\) by the same inequality.

Distinct light cycles are disjoint. If two meet and differ, take a shared vertex whose successor in the first cycle is outside the second. Every member of the second then sees that successor, so chordlessness and uniqueness of its first-cycle predecessor imply there was only one shared vertex. The two different successors of that vertex now see each other by common exits, impossible.

Define \(N(S)=\sum_{T\subseteq S}\lambda_T\), summing only light cycles. A key monotonicity holds for the following operation. Delete \(u\), add its full weight to \(z\ne u\), and ensure that every surviving old parent of \(u\) sees \(z\), preserving all other old arcs between survivors. Only arcs to \(z\) from these parents may be added. Require that the result is \(q\)-free. For every surviving set \(S\),
\[
                        N_{\rm new}(S)\le N_{\rm old}(S).
\]
Indeed \(z\) has new weight at least two and cannot belong to a new light cycle. Thus the internal cycle is old. If \(z\) is seen externally by the cycle, all its members see it. Each must have seen **both** \(u,z\) before, since otherwise its out-weight rose by at least one, impossible by the strict slack bound. The old boundary weight therefore equals the new one. If \(z\) is unseen, none saw \(u\), and the boundary is unchanged.

## 2. The backward separator theorem

For a nonempty seed set \(S\) use a fresh source with arcs to \(S\). Its positive ball of radius \(j\) is
\[
 J_j(S)=\{x:\text{some }s'\in S\text{ reaches }x\text{ in }0,\ldots,j-1\text{ steps}\},
 \qquad J_0(S)=\varnothing .
\]
For \(S=O(o)\) this equals \(H_j(o)\) through \(q\). Let \(1\le j\le q\) with \(j=1\) or \(2(q-j+2)\ge\delta\), and \(0<s\le\min(\delta,w(S))\). Then
\[
 \boxed{\quad w(J_j(S))+N(J_{j-1}(S))
       \ \ge\ (j-1)\delta+\min\{s,2(q-j+1)\}.\quad}                 \tag{1}
\]
The range includes the half-radii and \(l+1\) when \(l+1\le q\).

### Reduction and permissible operations

Induct on \(j\), simultaneously over graphs, weights, seeds and \(s\) at fixed \(q,\delta\). Radius one is immediate. At \(j\ge2\) choose a failed instance minimizing the natural number \(|X|\), where
\[
                R=S,\qquad X=J_{j-1}(R),\qquad Y=J_j(R).
\]
There is no minimization over real masses. Trim the seed to an inclusion-minimal subset of mass at least \(s\). Both terms on the left can only decrease, so minimality persists. Now \(|R|\le\lceil s\rceil\le D\). A singleton seed \(\{c\}\) is impossible, since \(Y\) contains \(c\) and its disjoint \(H_{j-1}(c)\), while \(H_{j-2}(c)\subseteq X\). Apply induction at the ordinary root \(c\) with demand \(\delta\).

Every row of \(X\) has all its successors in \(Y\). Retain exactly these rows, replace the rows of \(Y\setminus X\) by arcs to a fresh vertex of a fresh directed \((q+2)\)-cycle, and give every fresh vertex weight \(\max(1,\delta)\). Discard the rest. All degrees are adequate, no short cycle is introduced, and the two balls and all charges inside \(X\) are unchanged. This makes all return paths into \(X\) from outside impossible. Use it before making a transfer.

Deleting a vertex of \(X\) strictly decreases the support of the new prefix if none of the old distances from the source decreases. It suffices that every added arc ends at an old depth at most two and begins at depth at least one. The old depths then still satisfy the one-step upper bound along every surviving arc, so they are lower bounds on new distances. The new \(Y\) has mass at most the old one if the recipient is in old \(Y\), and the charge cannot increase by §1. When a deleted seed has its weight transferred to another seed, simply remove it from the seed set. The demand \(s\) is still met. In all these cases a smaller failed instance is impossible.

Every vertex of \(X\) has a parent in \(X\). A nonseed has one along a shortest source path. A parentless seed can be transferred to any other seed without changing surviving incidences. Also, if a nonseed of weight below \(\delta\) has just one parent \(p\) in \(X\), transfer it to another successor of \(p\) in \(Y\), which exists by the degree bound. No new arc is needed in either operation. This last observation does not require the recipient to have depth at most two, since no arc changes.

### Choice of anchor

If \(R\) is acyclic, take a source \(c\) in its induced digraph. It has a parent in \(X\setminus R\). Otherwise \(R\) is exactly a chordless \(D\)-cycle. If some vertex \(c\) of it has a parent in \(X\setminus R\), choose that \(c\).

The remaining case is a cyclic \(R\) with no such entry. Put \(B=O(R)\setminus R\). If \(B=\varnothing\), each successor on the cycle weighs at least \(\delta\), so \(w(Y)\ge D\delta\), enough. Otherwise
\[
 Y=R\sqcup J_{j-1}(B),\qquad X=R\sqcup J_{j-2}(B).
\]
A return to \(R\) along any of the indicated paths would enter it from \(X\setminus R\). Apply induction to \(B\) at demand \(\min(\delta,w(B))\). Since \(w(R)\ge D\ge\delta\),
\[
 w(R)+\min(\delta,w(B))+(2\delta-w(R)-w(B))_+\ge2\delta.
\]
The positive part is exactly the charge of \(R\) when it is light. Adding proves (1), so this case cannot fail.

### Backward layers and the two-step replacement

Let \(\gamma=q-j+1\). Inside \(G[X]\) take the inclusive backward ball \(B_h\) of \(c\) to radius \(h\), with \(B_0=\{c\}\) and \(W_h=B_h\setminus B_{h-1}\) for \(h\ge1\). The forward ball \(H_{j-1}(c)\subseteq Y\) is disjoint from \(B_\gamma\) by girth, since the concatenated walk would have length at most \(j-1+\gamma=q\). Induction at \(c\) and inclusion \(H_{j-2}(c)\subseteq X\) give
\[
 w(B_\gamma)\le w(Y)-w(H_{j-1}(c))\le w(Y)+N(X)-(j-1)\delta
 <\min(s,2\gamma)\le D .        \tag{2}
\]
Thus the entire backward ball has at most \(q\) vertices and is acyclic. Every \(W_h\) through \(\gamma\) is nonempty. Otherwise \(B_{h-1}\) would be closed under all parents in \(X\) and have no source. There is \(u\in W_1\setminus R\).

Suppose \(W_h=\{p\}\) for \(2\le h\le\gamma\). Take a source \(y\) of the acyclic \(G[B_{h-1}]\). All its parents in \(X\) lie in \(W_h\), so \(p\) is its unique parent and \(y\in W_{h-1}\). Its weight is below \(\delta\) by (2). Unique-parent deletion therefore forces \(y\in R\). In the acyclic seed case \(W_1\cap R=\varnothing\), excluding \(h=2\).

For \(h\ge3\), choose \(z\in O(y)\setminus B_{h-1}\), possible by (2). It has depth at most two and lies in \(Y\). Transfer \(u\) to \(z\), giving every former parent \(a\in X\) of \(u\) the arc \(a\to z\) if missing. All such \(a\) lie in \(B_2\subseteq B_{h-1}\), so no loop is added. The only issue is girth.

A shortest new forbidden closed walk would be a simple cycle, using just one new arc \(a\to z\) since all new arcs enter \(z\). The remaining old path from \(z\) to \(a\) lies in \(X\) by the no-return construction. Its first entrance into \(B_{h-1}\) must come from \(p\), the unique outside parent vertex of that set. In the old graph replace the portion \(p\leadsto a\to z\), of length at least two, by
\[
                              p\longrightarrow y\longrightarrow z .
\]
This gives a positive old closed walk no longer than the new one. Thus the transfer is legal and contradicts minimality. This argument also covers \(z\notin X\), when there is no return path in the first place.

In the acyclic case \(B_\gamma\) now has at least \(1+1+2(\gamma-1)=2\gamma\) vertices. In the cyclic case \(W_1\) already contains both a cycle predecessor and an outside parent. For \(\gamma\ge2\) the count is at least \(1+2+1+2(\gamma-2)=2\gamma\), and for \(\gamma=1\) it is at least three. This contradicts (2) and proves (1).

**Consequences.** With no light cycle, \(s=\delta\) and \(2\gamma\ge\delta\) give the stated pointwise theorem. For \(q=1\) radius one suffices directly. For every \(q\), the three disjoint parts \(H_l^+(x),\{x\},H_i^-(x)\) and transposition of the weighted reachability sum give
\[
  \sum_x w(x)\bigl(w(H_l(x))+w(H_i(x))\bigr)+\sum_x w(x)^2\le W^2.    \tag{3}
\]
This proves the second-moment assertion in the absence of light cycles. It also gives the sharp power pullback for every \(s=\lfloor q/t\rfloor\ge1,\ t\ge1,\ n\le s^2\). Apply the unit-weight theorem to the positive \(t\)-power, which is \(s\)-free by concatenation, at \(d=\lfloor(n-1)/s\rfloor+1\le s\). Some \(t\)-ball has size at most \(d-1\).

## 3. Paying for light cycles globally

Here is where simultaneous accounting gives more than the pointwise result. We prove the unrestricted additive-one theorem for \(q<\delta\le D\). For \(q=1,2\) both radii are at most one, so (3) suffices. Let \(q\ge3\) and suppose \(W<q\delta+1\). There are \(K\le q\) light cycles by disjointness and \(t\ge D\). If \(K=0\) we are done. In formulas involving a fixed cycle write \(B=B_T,\ v=v_T,\ \lambda=\lambda_T\).

For \(k=i,l\), count both occurrences when \(i=l\). Ordinary roots satisfy
\[
 w(H_k(x))\ge k\delta-N(H_{k-1}(x)).
\]
For \(x\in T\) **add \(k-v\)** to this lower bound. Indeed \(H_k(x)\) contains its first \(k\) distinct internal successors and \(J_k(B)\), disjoint since every exit is common and a return to any member would close a short walk from that member. Apply (1) with demand \(b=\delta-v\), using \(J_{k-1}(B)\subseteq H_{k-1}(x)\). Thus the extra contribution of \(T\) to the weighted sum in (3) is at least \(t(q-2v)\).

For the opposite side of the count, a charge of \(\lambda\) for \(T\) at \(x\) requires \(T\subseteq H_{k-1}(x)\). Such \(x\) cannot lie in \(T\), or in \(J_m(B)\) with \(m=q-k+1\). In the latter case any member of \(T\) can reach \(x\) in at most \(m\) steps, and \(x\) can return in at most \(k-1\). Also \(T\cap J_m(B)=\varnothing\). The mass of possible charged roots is therefore at most \(W-t-w(J_m(B))\). By (1)
\[
 w(J_m(B))\ge m\delta-v-(b-2k)_+-N(J_{m-1}(B)).
\]
The two \(m\)'s sum to \(q+2\), and the two positive parts sum to at most two, since \(b\le q+1\).

The sum over \(T,k\) of \(\lambda_T N(J_{q-k}(B_T))\) is at most \(\sum_T\lambda_T(K-1)\). Indeed for two different cycles, a forward inclusion of the second in the first exit cloud of radius \(q-k\) excludes reverse inclusion at radius \(k\), by concatenating the two paths using common exits. Pair the two forward tests with the two reverse tests in opposite order. At most two tests per unordered pair can be true. Their total weight is at most \(2\lambda_T\lambda_{T'}\le\lambda_T+\lambda_{T'}\). Self-inclusions are impossible.

Consequently the total subtraction is at most
\[
 \sum_T\lambda_T\bigl(2W-2t-(q+2)\delta+2v+2+K-1\bigr)
 \ \le\ \sum_T\lambda_T\bigl((q-4)\delta+2+2\lambda_T+2+K-1\bigr).      \tag{4}
\]
For completeness put \(a=t-D\ge0,\ e=D-\delta\ge0\). We have
\[
 v\le1+a/D,\quad \lambda=v-a-e\le1-e-qa/D,\quad
 0\le a<D/q,\quad
 t(q-2v)\ge D(q-2)+a(q-4-2/q).
\]
The last bound follows by expansion and \(a/D<1/q\). For \(q\ge4\) the summand on the right of (4) is at most \((q-4)D+q+5\). The gap from \(D(q-2)\) is \(q-3\), which absorbs even the loss \(2D/q^2\le5/8\). For \(q=3\) the summand is at most \((1-e-3a/4)(4+e)\le4-3a\), whereas the surplus is at least \(4-5a/3\). Thus the weighted forward sum is at least \(q\delta W\), and (3) contradicts \(W<q\delta+1\). This last argument was conditional on a small total mass. It proves the additive-one conclusion without asserting an unrestricted second-moment refinement above \(q\).

## 4. What the LP, averages and SNC do and do not supply

### 4.1 Fixed incidences

For any fixed nonempty support \(F\) let \(M_{uy}=1_{u\to y}\) on \(F\) and \(r=\delta{\bf1}-Mw\). The exact primal and dual are \(\min {\bf1}^\top\Delta\) for \(M\Delta\ge r,\Delta\ge0\), and \(\max r^\top\alpha\) for \(M^\top\alpha\le{\bf1},\alpha\ge0\). A zero row makes the primal infeasible and the dual unbounded. Otherwise a constant increment \(\delta\) suffices, the dual is bounded coordinatewise by one and equality follows from finite LP duality. For clarity, separate \((r,c)\) for any \(c\) below the optimum from the closed finitely generated cone of \((M\Delta-h,{\bf1}^\top\Delta+k)\) with all variables nonnegative. A separator positive on the point and nonpositive on the cone is \((\alpha,-\beta)\) with \(\alpha,\beta\ge0,\ M^\top\alpha\le\beta{\bf1}\). Feasibility forces \(\beta>0\), giving dual value above \(c\) after normalization. Compactness and weak duality finish. All examples below have explicit equal witnesses or a zero row.

For a first failure put \(X=H_{j-1}, A=L_{j-1}, P=X\setminus A, L=L_j,\ v=\delta-w(L)>0\). The fixed-support bound \(|A|(\delta-v)\) follows by paying one successor per deficient row. It is sharp even for disjoint rows in an acyclic \(A\). Increasing \(w(y)\) changes only the rows pointing to \(y\). A path \(a\to b\to c\) with no shortcut does not propagate a payment on \(c\) into row \(a\).

Here are exact limits of this relaxation. A genuine failed half-ball on the diagonal would contradict §2, so none of these examples is described as one.

* In an actual three-layer graph take \(q=d\ge3\), \(P=\mathbb Z/(qd+1)\) with steps \(1,\ldots,d\), a source seeing \(P\), and \(0\in P\) also seeing \(k\le d\) independent vertices \(a_1,\ldots,a_k\). Each \(a_h\) sees \(h\in P\) and a common exit of weight \(d-1\) feeding a fresh directed \(D\)-cycle of weight \(d\) per atom. Other weights are one. Returning from \(h\) to zero takes at least \(q\) steps. For any \(m\) surviving \(A\)-rows the bill is exactly \(m(d-1)\), by paying the distinct columns \(h\) and setting \(\alpha=1\) on just those rows. Deleting all \(A\) is free here. This realizes the full private-column cost at \(v=1\), with a large interior.
* For an exact opposite extreme take \(X\) a single directed \(D\)-cycle, \(k\) consecutive rows marked \(A\), \(1\le k\le q\). Give the successors of marked rows weight one and all other successors weight \(d=q\). The marked rows can also see a common outside atom of weight \(d-1\). On \(X\), \(A\) is a DAG with an exit, and the same unit dual proves the exact bill \(k(d-1)\). Every nonempty proper support has a zero row. Even allowing arbitrary deletion from two layers and redistribution down to weight one leaves minimum final mass \(Dd\), since every successor must weigh at least \(d\). For \(k=q\), \(w(X)=2q\) yet this minimum exceeds \(qd+1\). This is an incidence obstruction to using just the row floors, acyclicity and girth. The labels for \(k>1\) need not be BFS layers. For \(k=1\), taking a source seeing \(X\setminus A\) gives genuine layers. In general allowing downward shifts on survivors simply resets the baseline to one on \(F\) and minimizes \(|F|\) plus the new bill, then minimizes over allowed supports.
* Trap-freeness does **not** imply acyclicity. In the first construction replace \(A\) by a \(D\)-cycle, with each vertex seeing its successor, \(1\in P\), and an outside atom of weight \(d-2\). Here \(v=2,\ w(A)=d+1<d+v\), every row has an exit to \(P\), and no subset has internal floor two. The cycle remains. The common column gives bill \(d-2\), certified by one dual row.

These examples distinguish the fixed LP from the transfer in §2. In particular, after §2 every successful fixed-incidence completion on a nonempty \(q\)-free support with floor \(\delta\le q\) must have final mass at least \(q\delta+1\). An incidence-only counterexample to the actual first-failure theorem is impossible. The separator proof instead preserves a putative **failure** while decreasing its support. It never needs to round a dual packing or to pay for an independent sample.

### 4.2 Global versus individual estimates

Equation (3) and §3 use all roots simultaneously. On the diagonal, multiplying the pointwise bounds by \(w(x)\) gives the proposed averaged cumulative invariant at every stated radius. The corresponding assertion for individual **increments** fails even on strongly connected outregular graphs.

Here is a family for \(q=d\ge6\). Use \(N\) chain vertices \(x_h\), each seeing a common set \(B\) of \(d-1\) vertices and the next chain vertex, with the last seeing instead vertex zero of \(C=\mathbb Z/(2q+1)\). Each \(B\)-row sees \(d\) consecutive vertices of \(C\), using starts \(0,d,2d,\ldots,(d-2)d\) modulo \(2q+1\), covering \(C\). On \(C\) use steps 1 and 2 and the same \(d-2\) additional targets in \(U_1\). Use \(D\) consecutive cells \(U_1,\ldots,U_D\) with \(d-2\) vertices in the first and \(d\) in all others. Use complete joins to the next cell and let the last cell see \(x_1\) and \(B\). All vertices have degree \(d\). A cycle inside \(C\) takes at least \(D\) steps and a cycle leaving it traverses all cells. For \(h\le N-3\) the first three shells have sizes \(d,2q+2,d-1\), by following the chain and the common exits. Each remaining third shell is at most \(d^3\). Thus \(N>3+d^3(3+|B|+|C|+Dd)\) gives \(\sum_x |L_3(x)|<nd\). The script checks a much smaller instance by direct summation. The large second layer explains why cumulative growth survives.

There is also a precise limitation on extremal roots and native SNC. Take \(q=d\ge6\) and \(D\) cyclic cells of \(d\) ordinary vertices each, with complete joins to the next ordinary cell. Add \(z_0,\ldots,z_{l-1}\) alongside their respective cells, and two extra vertices in cell \(l\). One ordinary \(y\) in cell \(q\) replaces one target in cell zero by \(z_0\). For \(h<l-1\), \(z_h\) sees \(z_{h+1}\) and \(d-1\) ordinary vertices of the next cell. The last \(z\) sees the two extras and \(d-2\) ordinary vertices of cell \(l\). Both extras see the next ordinary cell. These are strong and outregular, and projection to the cyclic cells proves girth.

Every positive layer through \(q\) stays in its own cell. From step two on, all ordinary vertices of that cell are reached since at least two ordinary parents are available and at most one is exceptional. Hence the unique maximum \(l\)-ball is at \(z_0\), of size \(ld+l\). Attaining it requires both extras in cell \(l\) and one extra at every other step from 2 through \(l\), forcing the run to end at \(l\) and to start on the extra chain. Its reverse \(i\)-ball has size \(1+(i-1)d\), by the unique parent \(y\). The paired sum is below \(qd\). The last \(z\) minimizes forward volume and last shell, with values \(ld,d\), and has reverse volume only \(i\). Its paired sum too is below \(qd\), so a minimum paired sum need not work either.

In fact the last \(z\) passes the SNC doubling tests in both orientations for every power \(1\le r\le i\). Its first \(i\) reverse shells are singletons and later ones nonempty. Its first \(i\) forward shells have size \(d\) and later ones at least \(d\). The second neighborhood in the positive \(r\)-power is \(H_{2r}\setminus H_r\). More generally the repository's real SNC on that oriented power yields at some root \(2w(H_r^+)\le w(H_{2r}^+)\le W-w(x)-w(H_{q-2r}^-)\). No minimum reverse degree follows. These examples refute automatic witness selection, even with simultaneous doubling tests. They have \(n>qd\) and do not refute the counterfactual small-order implication. The usable coupling is the backward ball **inside \(X\)** in (2), followed by the global count (3)–(4).

### 4.3 A simultaneous return constraint

An additional way to use all roots is to record exactly how much reverse incidence a deficient root can tolerate. Suppose \(j\le l\) is the first failing radius **over all roots** in a graph with minimum out-mass \(\delta\), with deficit \(\tau=j\delta-w(H_j(o))>0\). This conditional calculation uses no upper bound on \(\delta\). For any cut \(1\le t<j\) let \(R=H_t(o), E=H_j(o)\setminus R,\ r=j-t,\ h=q-2r\ge1\), and \(s_x=w(R\cap H_r(x))\) for \(x\in R\). Put \(e=w(R)-t\delta\). Then
\[
 \sum_{z\in E} w(z)
 \max_{\substack{y\in R\\z\leadsto y\ \text{in at most }h}}(w(y)+s_y)
 \ \le\ \sum_{x\in R} w(x)(s_x-e-\tau),                    \tag{5}
\]
where an empty maximum contributes zero.

Assign each eligible \(z\) to a maximizing \(y\), with \(c_y\) the assigned mass. For any \(x\in R\), \(H_r(x)\subseteq H_j(o)\) has weight at least \(r\delta\), so \(w(E\setminus H_r(x))\le s_x-e-\tau\). All mass assigned to \(x\) and to any \(y\in R\) reaching \(x\) in one to \(r\) steps lies in that missed set, since \(r+h+r=q\). Thus
\[
 c_x+\sum_{y\in R:\ x\in H_r(y)}c_y\le s_x-e-\tau.
\]
Multiply by \(w(x)\) and sum. This proves (5) and also works with split assignments up to each supply \(w(z)\). In unit weights with \(t=1,\ |R|=d\), any matching of distinct returning vertices to \(R\) misses at least \(1+\tau\) heads. Indeed the missing heads have combined \(1+s_y\) at least \(d(1+\tau)\), and \(1+s_y\le d\). The out-prime examples in §5 have no such short returns at their failed second ball. This transport inequality alone does not force any returns. The separator argument obtains them instead from minimality inside \(X\).

## 5. Out-prime sharpness and the quotient

A proper set \(M\) of at least two vertices is an out-module if the rows restricted to the complement are identical. Collapsing it with union incoming arcs and common outgoing arcs preserves \(q\)-freeness. A short simple cycle through the quotient vertex lifts by choosing the member realizing the incoming edge, which also supplies the required exit. The original is a spanning subdigraph of the corresponding lexicographic product. Thus `direct_subBlowup_weighted_ch` excludes such a module in a support-minimal counterexample to the **unrestricted universal score statement**, by applying that statement to the smaller quotient and fibers. A minimum-order counterexample at a fixed floor does not automatically supply those hypotheses. In particular a cycle member with one internal successor can lose that successor upon contraction. The mass of the collapsed vertex affects its parents, and its own out-weight is just the external mass.

### Continuous sharpness

For \(q\ge2,\ D<\delta\le D+1\), take a distinguished vertex \(o\), a directed \(D\)-cycle \(T=t_0,\ldots,t_q\), vertices \(b,c,x_1,\ldots,x_{q-1}\), and put \(x_q=o\). Use
\[
 o\to T,\qquad T\to c,\qquad T\setminus\{t_0\}\to b,\qquad
 b\to c,x_2,\quad c\to x_1,\quad x_h\to x_{h+1}\ (1\le h<q).
\]
Give \(t_1\) weight two, all other cycle vertices and \(b\) weight one, \(c\) weight \(\delta-2\), and the \(x\)'s including \(o\) weight \(\delta\). Every row has mass at least \(\delta\). The graph is strong, and every cycle is internal to \(T\) or returns through \(o\) in at least \(q+1\) steps. Yet
\[
                       w(H_2(o))=q+2+\delta-1<2\delta.
\]
Scaling all weights from \(\delta=D+1\) handles larger floors.

In a strong graph any proper nontrivial out-module lies in the in-neighborhood of a common exit. The only possible nonsingleton in-neighborhoods here are \(\{o,t_{h-1}\}\) at \(t_h\), \(T\cup\{b\}\) at \(c\), a subset of \(T\) at \(b\), and \(\{b,x_1\}\) at \(x_2\). The first and last pairs are separated by \(c\). A mixture of \(b\) and cycle vertices inside \(T\cup\{b\}\) is separated by \(x_2\). A subset of \(T\) of size at least two would have to be successor-closed by uniqueness of the cycle predecessor. But all of \(T\) is split by \(b\). This proves out-primality, including \(q=2\).

### Unit weights

For \(q\ge2,\ d\ge q+2\) use \(o\to T\), where \(T=1,\ldots,d\) is a directed \(d\)-cycle with extra arc \(1\to d-q+1\). The shorter cycle has length \(q+1\). Use a disjoint \(R=\mathbb Z/(qd+1)\) with steps \(1,\ldots,d\), replacing the step-one edge of \(r_*=qd\) by \(r_*\to o\). All of \(T\) see \(B=\{0,\ldots,d-2\}\subset R\), except that 1 omits zero. The graph is strong since steps two and three survive, and it is \(d\)-outregular. A cycle through \(o\) must travel from \(B\) to \(r_*\), which alone takes at least \(q\) steps. The internal girths are at least \(q+1\) by the step sum and the two cycle lengths. Now \(|H_2(o)|=2d-1\).

Any proper nontrivial out-module in \(R\) lies in a cyclic interval of \(d\) consecutive predecessors of an exit. In that interval's linear order the largest member sees its step-\(d\) target outside the set, and the smallest cannot see it since \(2d<|R|\). Thus an out-module of the entire graph meets \(R\) in all, one or zero vertices. All forces the whole graph by the unique exit to \(o\) and then the exits to \(T\). One mixed with \(o\) is split by an external \(R\)-target. One mixed with \(T\) but without \(o\) is split by \(o\) for \(r_*\), or by \(d\) versus at most \(d-1\) external \(R\)-targets otherwise. With no \(R\), a mixture of \(o,T\) is split by \(R\), and 1 is separated from the other cycle vertices by zero. The remaining directed path to 1 has injective successor, precluding a nonsingleton module. This proves sharpness. Since these are order-safe graphs, they obstruct the pointwise extension only.

## 6. A separate improvement for trap-free graphs

For \(q\ge10^9,\ q\le\delta\le q^2/56\), any first failure through \(l\) at a root forces a nonempty \(U\subseteq A=L_{j-1}\) with
\[
                  O(U)\subseteq U\cup L_j,\qquad
                  w(O(u)\cap U)\ge v=\delta-w(L_j)>0\quad(u\in U).
\]
Consequently graphs excluding these traps satisfy pointwise half-radius growth and (3)'s second-moment conclusion. For smaller \(\delta\le q\) use §2. The condition concerns all possible ranks. Out-primality alone does not exclude these traps, as the second-layer examples in §5 show. A sufficient intrinsic exclusion is the absence of any nonempty \(U\) with \(w(O(U)\setminus U)<\delta\) and \(w(U)+w(O(U)\setminus U)<2\delta\) in the relevant layers.

Here the new ingredient is to share the paths from the retained prefix before sampling the preceding layer. We give the details since this result uses a different method. Decimal constants in this section denote exact terminating rationals.

**Two repository inputs.** Use the already proved real Shen order for degrees up to \(\lfloor q/2\rfloor+1\) and `weighted_slope_one_qFree_bound` from `DATG/Core/LayeredGirth.lean`. The latter gives mass at least \((q-6\sqrt q)\delta\ge .999q\delta\) on any nonempty completed support of floor \(\delta\). No assumption about preservation of trap-freeness by completion is needed.

**Sampling calculation.** Keep a fixed set \(P\), sample a disjoint ordered set \(Y\) independently with probabilities \(1-\exp(-w(y)/t)\), and call the sample \(S\). A row in \(Y\) has a fixed exit or earlier out-mass at least \(E>0\). To activate a vertex pay \(\delta\) there. If it has a fixed exit, pay \(\delta\) at that exit and stop. Otherwise stop if an earlier successor was sampled, and on a miss recurse at the earliest successor. All samples are activated. The chain has expected length at most \(M\) if
\[
 M\ge2,\qquad e^{-E/t}\le1-1/M.
\]
Indeed the miss test uses no indices earlier than the earliest successor, whose further chain depends only on those earlier indices. Independence gives the induction \(1+e^{-E/t}M\le M\). Activation of a sample is independent of its own earlier tests. Total expected sample cost is at most \(\delta M w(Y)/t\). A specified additional starting vertex in \(Y\) or \(P\) costs at most \(M\delta\) in expectation, with a single deposit for \(P\).

Suppose fixed boundary rows \(Z\subseteq P\) have out-mass at least \(\delta\) in \(P\cup Y\). For \(x\in Z\) put \(k=w(O(x)\cap Y)\). If it hits a sample, no repair is needed. On a miss with \(k<\delta\), deposit \(k\) on a fixed successor. Otherwise activate the earliest successor in \(Y\), whose chain is again independent of the miss event. The expected cost per row is at most \(.37t\) provided \(t\le q\) and \(M q e^{-q/t}\le .37t\), since \(k e^{-k/t}\le t/e\) and the function decreases for \(k\ge t\). Here \(1/e<.37\) by the fourth Taylor polynomial at one. Other fixed rows must have sufficient fixed mass or be explicitly repaired. Keep only the fixed set and activated vertices, adding all deposits to their original weights. Every kept row has out-mass at least \(\delta\) by construction. The expected total is bounded by original mass on the available vertices plus the listed costs. This is the descending-chain calculation of `RepairSampling.lean` with full target \(\delta\), justified here directly.

**Application.** Write \(X=H_{j-1},\ A=L_{j-1},\ C=L_{j-2},\ F=H_{j-3}\), and \(Z=L_{j-3}\) for \(j\ge4\), empty otherwise. Radius one cannot fail and at two \(U=A\) works. For \(j\ge3\) put \(a=w(A),c=w(C)\). First failure gives
\[
 0<v\le\delta,\quad w(X)<(q+1)\delta/2,\quad
 a<\delta+v,\quad a+c<2\delta+v,\quad a+c+w(Z)<3\delta+v.
\]
All outgoing edges of \(X\) lie in \(X\cup L_j\), with only \(A\) able to leave \(X\). Use the following parameters, scaling all entries except \(M\) by \(q\).

| regime | \(t/q\) | \(M\) | \(E/q\) | peeling threshold divided by \(q\) |
|---|---:|---:|---:|---:|
| \(.068q<v\le.165q\) | .100 | \(18/7\) | .050 | .018 |
| \(v>.165q\) | .180 | 2 | .129 | .036 |
| \(v\le.068q\) | .185 | 2 | .130 | .036 |

For each row \(1+x+x^2/2+x^3/6\) at \(x=E/t\) is at least \(M/(M-1)\), and at \(x=q/t\) is at least \(Mq/(.37t)\). Thus both exponential tests hold. Peel the sampled set by repeatedly choosing a row with remaining internal mass below the indicated threshold \(r\). Such a row exists on each nonempty remainder by Shen, since the sampled set has weight below \(qr+1\). Indeed the respective upper bounds are \(\delta+.165q,2\delta,2\delta+.068q\), each below its stated \(qr\). Thus a row avoiding fixed exits loses less than \(r\) to later successors.

In the first two regimes sample \(A\), fix \(H_{j-2}\), and repair the boundary \(C\). The earlier mass of a row without fixed exit exceeds \(v-r\), enough for \(E\). In units \(q\delta\), the extra cost is at most
\[
                 \frac{Ma}{tq}+.37\frac{t}{q}\frac{2\delta+v-a}{\delta}.
\]
It is affine in \(a\). At zero use \(v/\delta\le .165\) or 1. At \(\delta+v\) use \((\delta+v)/q^2\le 1/56+.165/q\) or \(2/56\), respectively. Both regimes cost less than .497.

In the third regime suppose there is no stated trap. Every nonempty subset of \(A\) has an exit to its complement in \(X\). Order \(A\) by repeatedly choosing a vertex with an exit to \(H_{j-2}\) or an earlier vertex. Retain the shortest prefix \(A'\) leaving deleted mass at most \(\delta-.167q\). All but its last atom together have mass below \(a-\delta+.167q\) if nonempty, and
\[
                     |A'|\le1+\max(0,a-\delta+.167q).
\]
Choose \(Z'\subseteq A'\) of size at most \(q/4000\) meeting every \(C\)-row with out-mass at least \(h=.001q\) in \(A'\). To see this, include the last atom when present, and on the rest use independent probabilities \(1-\exp(-\eta w/h)\) with \(\eta=q/10^6\). Append one witness per missed heavy row. Expected size is at most
\[
         1+.235q\,\eta/h+q^2 e^{-\eta}\le 2+.000235q\le q/4000 ,
\]
since \(|C|\le q^2\) and \(\eta^8/8!\ge q^2\) throughout this range. Fix one realization of at most that size.

From each chosen vertex follow decreasing exits up to the first target in \(F\cup C\). Let \(A''\) consist of the union of the traversed vertices in \(A'\). Prepay \(\delta\) **once per vertex** of \(A''\), and activate the at most \(|Z'|\) terminal targets. Sample \(C\) with fixed set \(F\cup A''\) and boundary \(Z\). If a row in \(C\) avoids the fixed set, it misses \(Z'\), so it has internal mass at least \(.167q-h\) before peeling. This gives the stated \(E\). Rows in \(A''\) are paid along the paths. If \(F\) and \(A''\) were both empty at \(j=3\), the same internal floor throughout the nonempty \(C\) would already contradict Shen. For \(j>3\), \(F\) is nonempty.

The extra cost in units \(q\delta\) is bounded by
\[
 \frac1q+\frac{\max(0,a-\delta+.167q)}q+\frac1{2000}
 +\frac{2c}{.185q^2}+.185\cdot.37\,\frac{3\delta+.068q-a-c}{\delta}.
\]
By convexity check \(a=0,\delta+.068q\), each with \(c=0,2\delta+.068q-a\). Using \(\delta/q^2\le1/56,\ q/\delta\le1\) gives less than .498 at all four corners. Adding the original mass fraction \((q+1)/(2q)\) gives less than .999 in every regime, contradicting the completed-support bound in expectation. This proves the claim.

## 7. Lean 4.35 implementation plan

The diagonal has a short independent dependency path. Everything below names proposed modules or declarations unless explicitly identified as existing. The script is not a proposed Lean dependency.

### First milestone, all \(q\) diagonal only

Use a fixed ambient `V : Type u` with `Fintype V`. There is a way to avoid the fresh tail and any change of universe in the formal proof. Work with a finite **prefix** on the ambient type whose rows outside \(X\) are empty. Require the degree floor only on \(X\). For the induction step at radius \(j-1\) from seed \(O(c)\), the new required rows lie in \(J_{j-2}(O(c))=H_{j-2}(c)\subseteq X\). Delete all other rows before applying induction. The new radius-\((j-1)\) ball is unchanged because every path to it uses only required rows before its endpoint. This proves the stronger local formulation. A deleted atom may stay in the ambient type with all incident edges erased and weight reset to one. It contributes to neither prefix nor ball. Only minimize the **cardinality of the reached prefix**.

1. In `DATG/Core/BackwardSeparator.lean` import `DATG.Core.DegeneratePeeling`. Define `seedBall G R 0 = ∅` and `seedBall G R (k+1) = GaloisResidual.reachBall G k R`. Prove the recurrence by adjoining the outgoing image, monotonicity, and `seedBall G (G.outN {c}) k = puncturedOutBall G c k` for \(k\le q\). Use existing `mem_reachBall`, `ReachIn`, `reachIn_trans`, `dirDist_le_coe_iff` and `mem_puncturedOutBall`. In the recurrence separate \(k=0\) since the first step inserts the seed.
2. Define `backLayer` by differences of inclusive predecessor closures in \(X\), starting at \(\{c\}\). Prove the outside-parent lemma directly from the recurrence. Translate membership to `ReachInOn` of length at most the index. For sets of cardinality at most \(q\), get a source by applying existing `LayeredGirth.qFree_lt_card_of_sinkFree` to the reversed induced graph under the contrary assumption. Prove reversal by induction on `ReachIn` with concatenation. This avoids a separate acyclic-order development.
3. Define `transfer G u z` by removing all arcs incident to \(u\) and including \(a\to z\) whenever \(a\to u\) previously, with precondition \(z\not\to u\). Use `if x = z then w z + w u else if x = u then 1 else w x`. Prove the out-mass comparison by splitting on membership of \(u,z\) in a row. For the mass upper bound sum first over \(Y\setminus\{u\}\), then use `wSet_mono`. Prove the new seed balls lie in the old ones by recursion, treating the first step separately. Plain deletion into an existing common target needs only subgraph monotonicity.
4. Isolate `qFree_transfer_of_single_entry`. Its inputs can be just a set \(B\), a vertex \(p\notin B\) through which every outside entry passes, \(I(u)\subseteq B,\ z\notin B\), and an old two-step walk from \(p\) to \(z\). A Lean-friendly proof splits any forbidden walk at a changed edge and rotates to start at \(z\). Cut at the first positive return to \(z\). All but the last edge are old since added edges end at \(z\). If the last edge is new, split the old prefix at its first entrance to \(B\), then append the two old edges. Formalize these splits by induction on the exact length or by a path indexed by `Fin (n+1)`. No simple-cycle enumeration is necessary.
5. Prove the local bound by induction on \(j\), generalizing the graph, weights and seeds. Inside the step use strong induction on \(|X|\) at fixed \(j\). For the diagonal take demand \(\delta\) throughout and omit \(N\). Trim seeds by a secondary induction on their cardinality, or take an inclusion-minimal sufficient subset before choosing a least failure. If trimming leaves \(|X|\) unchanged, retain that trimmed witness directly. The source of \(R\) always exists since \(|R|\le q\). Apply the induction hypothesis at \(O(c)\) after clearing irrelevant rows as above. The disjointness needed for (2) is `reachIn_trans` with \(j-1+\gamma=q\). Every recursive transfer erases at least one reached prefix vertex. Finish via `card_le_wSet_of_one_le` and the induction \(|B_h|\ge2h\) starting at \(h=1\).
6. Export in `DATG/Targets/CH/UpperHalfPlane.lean` with core `QFree` and the existing bridge `DATG.Targets.CH.qFree_iff_core`. The desired new public conclusion, in the notation already opened there, is

```lean
theorem ch_diagonal_all {V : Type*} [Fintype V] [Nonempty V]
    (G : Digraph V) {q d : ℕ} (hq : 1 ≤ q) (hd : 1 ≤ d) (hdq : d ≤ q)
    (hQ : DATG.Core.GaloisResidual.QFree G q)
    (hdeg : ∀ v : V, d ≤ outDeg G v) :
    q * d + 1 ≤ Fintype.card V
```

   First export the real ball theorem. Use existing `realWeighted_order_secondMoment_of_halfRadius` and `realWeighted_order_add_one_of_secondMoment`, then specialize to ones and cast. Alternatively feed unit-weight ball growth to `card_order_of_halfRadius`. The single radius comparison \(2(q-j+1)\ge q+1\) for \(1\le j\le(q+1)/2\) is Presburger arithmetic. There is no loop over \(q,d\), no Bernoulli import needed in the new core proof, and no dependence on §3 or SNC.

### Second milestone and verification

In `DATG/Core/LightCycleCharge.lean` index cycles by vertex **sets** of size \(q+1\) with a cyclic ordering witness, avoiding a factor from rotations. Package §1 as disjointness, strict slack and transfer monotonicity lemmas. Define \(N\) by a filtered powerset sum. For the local prefix theorem count only cycles wholly in the required rows, whose full outgoing incidence is retained. When clearing more rows for induction, charges on the smaller prefix are unchanged. Use the same local proof with general \(s\), a cyclic-seed branch and a single extra radius. For §3 expand the two radius sums as two terms even for even \(q\), exchange the root and cycle sums via `Finset.sum_comm`, then add each ordered-pair sum to its transpose to apply the exclusion inequality. Refactor the disjointness and reversal portion of the existing second-moment proof into (3). Keep the scalar inequalities separate, clearing positive denominators before `nlinarith`.

For §6 generalize the right-hand-side estimate inside `realWeighted_repair_sampling_bound` to an arbitrary lower-mass oracle and target equal to the full floor. Use `exists_reach_order_of_no_trapped` and the minimal prefix argument of `exists_reach_prefix_weight_bound`, retaining its penultimate mass inequality. The deterministic prefix union and terminal charges precede the existing product expectation. This extension is independent of both milestones.

In an authorized formalization pass, check each file separately with `lake env lean path/to/File.lean` and inspect `#print axioms` for each export, retaining only the repository's permitted standard axioms. No Lean files, project settings or CI were changed in this study.

## 8. Reproduction and boundaries

From the repository root run

```bash
python3 -u -B -W error tools/audit_zero_float.py studies/targets/ch/astra123_uhp_hidden_structure_strike/verify_astra123.py
```

The verifier checks the old 82/83 margin, equality of primal and dual values, all proper cycle-support deletions in the sample range, exact reachability and explicit transfers, charge monotonicity on legal ring transfers, virtual bounds, both out-prime families, the extremal roots and average-shell examples, and the rational inequalities in Sections 3 and 6. It tests out-primality by starting from every pair and repeatedly inserting all targets distinguishing a member from the fixed first member. Every containing out-module must contain this closure, and a fixed point is itself an out-module. The \(q=d=6,\ N=512\) example gives third-shell sum \(2985<3420\). The two maxima in the quadratic estimates are \(243130002079/490000000000\) and \(128723050259/259000000000\).

The finite graph runs are regression tests. No universal theorem above relies on extrapolating them. The argument stops short of an unconditional linear super-diagonal slope or \(d=2q+1\). In (2), once the backward ball can contain a whole \(q+1\) cycle, its source is no longer guaranteed. The out-prime examples show a genuine pointwise obstruction immediately beyond \(q+1\). They leave the global order question open there.
