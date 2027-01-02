# Honest Scorecard

| Status | Result |
|---|---|
| **PROVED [All-N]** | The coupled equations admit an exact description by subspaces and, on the pivot chart, by one block matrix. Three families of Rado inequalities decide simultaneous pivots and row injectivity at fixed right coefficients (§2). |
| **PROVED [All-N]** | A dual exact sequence identifies the part of \(W^\perp\) missed by the right action. A minimum over subsets bounds each cyclic vertex over any field and gives the **exact generic** \(\dim(K/H_P)\) from the initial rows. At zero it replaces both the rank-transfer and surjectivity requirements. A second, sufficient test uses just the opposite evaluation at the base point (§3). |
| **DISPROVED [Counterexample]** | Even with cross vanishing, both pivots, invertible right stack and bijective \(\Phi\), the right trace rank can be zero and the left rank at least \(2n((q-3)d+1)\) on every \(I(qd+1,d)\). Transpose doubling equalizes the ranks but loses surjectivity (§4). |
| **PROVED [All-N]** | Explicit self-paired certificates work on all tight intervals and on a family with unbounded degree, arbitrarily many distinct degrees, nonzero kernels and unrestricted last-channel updates (§4). |
| **PROVED [All-N]** | On integer lifts of a minimal weighted **CH** failure one can impose cross vanishing, both pivots and row injectivity **together**. A fractional neighborhood-cover condition excludes such minimal supports. On a separately minimized **shell** failure, the signed inverse gives a simultaneous Hall system and an explicit common choice of independent surjectivity and row-injectivity minors (§§5–6). |
| **DISPROVED [Counterexample]** | There is no universal row-injective coupling, even on strong graphs with only one positive-excess row and all others tight. On the hypothetical failure lifts, independent generic right coefficients annihilate the *entire* first tuple. At a suitable lift the necessary coupling locus has codimension growing quadratically in the scale (§§5–6). |
| **DISPROVED [Counterexample]** | Non-nested exact-length compositions fail even on a cycle. Nested compositions have the same universal shell question as graph powers. A single determinant over a nonfield Frobenius algebra can miss an entirely cyclic kernel with zero trace ranks. The natural graded lift has the correct dimensions but loses the required detector (§§1, 7). |
| **PROVED [All-N]** | A full matrix coefficient algebra with arbitrary full-span exact-distance subspaces cannot realize the telescoping excess and universal bracket closure together. The proof allows unrelated bases and asymmetric radii. A zero-radius matrix-unit exception at three fails surjectivity (§8). |
| **OPEN [Exact Obstruction]** | Unrestricted \(CH(3)\), \(CH(q)\), and the stronger shell statement. The remaining simultaneous condition is stated in §9. No failure graph is assumed to exist. |

# Directed Arithmetic Tensor Geometry · Astra 164

These are mathematical proofs and an [exact replay](verify_astra164.py). No new Lean verification is claimed. The starting points are [Astra 150 §§6–8](../../../core/astra150_core71_directed_symplectic_stew/report.md), [#61](../../../../DATG/Core/SymplecticTwoRelation.lean), [#77](../../../../DATG/Core/RelationTransversals.lean), [#78](../../../../DATG/Core/SymplecticChannels.lean), [#79](../../../../DATG/Core/DistanceChannel.lean) and the [CH criterion](../../../../DATG/Targets/CH/DistanceChannelCriterion.lean). The arguments below use their proved statements.

## 1. Which support axioms matter?

Use finite nonempty vertex sets, \(q\ge3,\ r=q-1\), and no positive closed walk of length at most \(q\). Write \(A=A_1\) for arcs, \(O_i=A(i)\), \(A_j\) for the union of positive walk relations through length \(j\), \(B_j=I\cup A_j\), \(B_0=I\), with negative subscripts empty. Write \(L_j=A_j\setminus A_{j-1}\), \(d_j(i)=|L_j(i)|\). Relation products follow the walk. We also use a pattern for its matrix space, or its indicator matrix when taking loads.

At three, \(X\) has odd supports \((A,A)\), even supports \((A,A_2)\), and outputs \((A_2,A_3)\). Generally they are \(A,A_j,A_{a+1}\) respectively. Both coefficient tuples have odd support \(B_{a+1-j}\) and even support \(B_a\) in position \((a,j)\). The row excess is
\[
 \delta_i=q d_1(i)-|A_q(i)|.
\]
A shell witness has \(\delta_i\le0\). A weighted CH failure has \(w_i+q w(O_i)>\sum w\) **in every row**, so gives a strict shell failure. The converse for a fixed weighted graph is not used.

**Composition test.** For \(R_j=A^j\) on the directed \(q+1\) cycle all positive lengths through \(q\) have zero diagonal and \(R_sR_t=R_{s+t}\) for \(s+t\le q\). Each final row has size one against demand \(q\). In particular both orders in the three-relation question hold. These tuples omit the inclusions forced by stationary steps. If \(R_1\subseteq\cdots\subseteq R_q\), \(R_1R_j\subseteq R_{j+1}\), and \(R_q\) misses the diagonal, induction gives \(A_j(R_1)\subseteq R_j\). Thus \(R_1\) is \(QFree(q)\), and a strict failure everywhere for the nested tuple gives one for its genuine positive balls with the same weights. Conversely the genuine balls are permissible tuples. The same implication follows from reflexive composition \(B_1 B_j\subseteq B_{j+1}\) when the positive products cannot return. Exact equality with graph powers is unnecessary for this universal inequality. A single positive row is possible even with genuine balls.

The two-relation proof in #61 uses generic block matrices, a dependence bound, Rado and a normalized solution of \(PF=QE\). For arbitrary matrix blocks \(EF=FE\) is not automatic. The easy scalar-channel rank symmetry is the equality up to sign of the two pulled-back forms by cyclic trace. Maximality and normalization are separate steps.

## 2. The coupled variety and the row test

Work over a field \(F\), infinite for simultaneous polynomial choices. Put \(N=rn\). In \(n\)-square blocks define
\[
 B_{aj}=P^a_{o,j},\quad C_{aj}=P^a_{e,j},\qquad
 D_{jb}=E^b_{o,j},\quad G_{jb}=E^b_{e,j}.
\]
Here \(B,D\) are stacks, distinct from the ball notation. The bracket is \([x,y]=\sum_j(x_{o,j}y_{e,j}-x_{e,j}y_{o,j})\) and \(\omega(x,y)=\operatorname{tr}[x,y]\). In \(D,G\) we interchange block indices only. At \(q=3\) the four equations are exactly
\[
 B_{a1}G_{1b}+B_{a2}G_{2b}=C_{a1}D_{1b}+C_{a2}D_{2b}
 \qquad(a,b=1,2).
\]
For a horizontal pair \(x=(u,v)\), \(\Phi(x)=uG-vD\). In vertical coordinates write \(\Psi_P(y)=B y_e-C y_o\), where each block of \(y\) retains its vertex orientation.

### 2.1 Full incidence description

The variety is the supported part of \([B\ C]\binom{G}{-D}=0\). More explicitly, for each \(0\le k\le N\), choose a \(k\)-plane \(S\subset F^{2N}\). Choose every column of \(\binom{G}{-D}\) in the intersection of its coordinate support with \(S\), requiring the columns to span \(S\). Independently choose each row of \([B\ C]\) in its support intersected with the annihilator of \(S\). This disjoint rank stratification parametrizes every point uniquely with its plane, since the plane must be the column image. Feasible planes are exactly those for which the column spaces admit \(k\) independent representatives from distinct positions, tested by the rank formula below. This describes singular fibers as well. It makes no irreducibility assertion.

On \(\det B\ne0\) the simpler unique parametrization is
\[
                 C=BM,\qquad G=MD,\qquad M=B^{-1}C.                  \tag{1}
\]
Choose supported \(B,D\), then impose the linear forbidden-entry equations on \(BM,MD\). For \(P=E\), let \(\tau\) interchange block indices without transposing entries. The extra equations are \(D=\tau B,\ \tau(BM)=M\tau B\). This also tests polynomial and triangular ansätze. At \(B=I\) the exact condition is \(M_{aj}=M_{ja}\) with support \(B_{\min(a,j)}\). No commutation of the different vertex matrices is required. Over a commutative block subalgebra the same symmetry of \(M\) suffices for general \(B\), by transposing the block product. By comparison, literal vertex transposition with the same labels confines each paired block to the intersection of its pattern and its reverse. In particular all radius-one blocks become diagonal.

If every vertex has a predecessor, cross vanishing, invertible \(B\) and onto \(\Phi\) force \(D\) invertible. Indeed \(\Phi(x)=(uM-v)D\). Each coordinate row vector in the \(rn\) output columns must lie in the row space of \(D\), by taking its vertex's predecessor as source. With \(D\) invertible the unrestricted row kernel is precisely the span of the \(N\) rows
\[
                        p_{a,j}=[B\ C]_{(a,j),*}.
\]
For any update by kernel rows, \(M\) stays fixed whenever the new \(B\) is invertible.

### 2.2 Three simultaneous Rado tests

Fix \(E\) with \(D\) invertible. Let \(Q_{a,j}\) be the intersection of the permitted row space for tuple \(a\), vertex \(j\), with the left kernel of \(\binom G{-D}\). For a family of subspaces \(V_c\), write the Rado test as \(\dim\sum_{c\in S} V_c\ge|S|\) for every subset \(S\) of labels. **A supported \(P\) with cross vanishing, both pivots and row injectivity exists exactly when all of the following tests pass.**

1. Test all \(Q_{a,j}\) projected onto odd coordinates.
2. For each \(i\), test the \(r\) spaces \(Q_{a,i}\) projected onto the odd coordinates at vertex \(i\).
3. For each \(i\), test all \(Q_{a,j}\) with \(a<r\) in the quotient by the row coordinate space \(X_i\).

Indeed the first two tests are exactly independent row selection for the specified determinants. Under the first determinant, the coefficients of \(x\) in the row kernel basis are \(uB^{-1}\). Last projection zero means a combination of prefix rows only. Row injectivity therefore says that these prefix rows remain independent modulo \(X_i\). Each test gives a nonzero minor in the same product of row spaces by linear Rado (#61, applied to bases). Their product can be made nonzero over an infinite field. Necessity follows by restricting independent rows. This is an exact test at fixed \(E\), without searching an update space.

A useful numerical version of Rado is
\[
 \max_{v_c\in V_c}\dim\langle v_c:c\in I\rangle
 =\min_{S\subseteq I}\bigl(|I\setminus S|+\dim\sum_{c\in S}V_c\bigr).       \tag{2}
\]
The right side is an upper bound. If it equals \(|I|-b\), append a common independent \(b\)-space to every subspace. Rado now supplies independent representatives. Projection loses at most \(b\) dimensions. Fixed nonzero rows can be handled by quotienting out their span.


## 3. What the trace argument actually needs

Keep the #78 hypotheses with \(r=s\), row-split \(X\), coordinate output \(Z=\bigoplus Z_a\), trace annihilator \(R\), and both odd stacks invertible. Explicitly, \(R_a=\{U:\operatorname{tr}(Uz)=0\ \forall z\in Z_a\}\), so an entry \(U(i,j)\) is permitted exactly when \((j,i)\notin Z_a\). The actions are \(L(U)=\sum_a U_aP^a\) and \(T(V)=\sum_b E^b V_b\) componentwise. The trace pairing between a horizontal row of matrices and a vertical column is the sum of traces of the block products. Write \(\widetilde L,\widetilde T\) for the actions with unrestricted coefficient matrices, \(L,T\) for their restrictions to \(R\), \(K=\ker\Phi|_X\), \(H=X\cap\operatorname{im} L\), \(W=X+\operatorname{im}L\), and \(c_\Phi,c_\Psi\) for the codimensions in \(Z\) of the two evaluations on \(X\). Use the corresponding horizontal or vertical ordering of \(Z\).

### 3.1 The missing quotient

There is an exact sequence
\[
 0\longrightarrow \widetilde T((\Phi X)^\perp)
 \longrightarrow W^\perp \xrightarrow{\ \Psi_P\ } Z
 \xrightarrow{\ \theta\ } (K/H)^*\longrightarrow0,\qquad
 \theta(z)([x])=\operatorname{tr}\big((uB^{-1})z\big).                     \tag{3}
\]
In particular, for onto \(\Phi\) the leftmost nonzero space is exactly \(\operatorname{im}T\). The other directions lift the outputs annihilating the normalized kernel. If \(\Psi_P(X)=Z\), one already has \(K=H\).

**Proof.** The two unrestricted graphs in (1) are \((U B,U B M)\) and \((D V,M D V)\) in their respective orderings. Thus \(\ker\Psi_P=\operatorname{im}\widetilde T\), and its intersection with \(X^\perp\) is the first space by the identity \(\omega(x,\widetilde T(V))=\operatorname{tr}(\Phi(x)V)\). Also \(\omega(\widetilde L(U),y)=\operatorname{tr}(U\Psi_P(y))\), so \(W^\perp\) consists of \(y\in X^\perp\) with \(\Psi_P(y)\in Z\). The annihilator of \(\Psi_P(X^\perp)\) is precisely the space of \(U\) for which \(\widetilde L(U)\in X\), i.e. the normalized \(K\) by (1). Double annihilation gives exactness at \(Z\). The common kernel of all \(z\in Z\) on \(K\) is \(H\), since \(Z^\perp=R\). Finite-dimensional duality gives surjectivity. Finally \(X\subset W^\perp\) by isotropy and the bracket inclusions. \(\square\)

Writing \(g=\dim K/H\) and \(g'\) for the reversed quotient (transpose and interchange \(P,E\)), #78 gives
\[
       2(g-c_\Phi)\ \le\ \rho(L)-\rho(T)\ \le\ 2(c_\Psi-g'),\qquad
       g+g'\le c_\Phi+c_\Psi.                                             \tag{4}
\]
Here \(\rho(L)\) abbreviates the rank on the image. The second bound follows from the first on the transposed system. The exact left difference with \(W^\perp\) in place of \(T\) is \(2(g-c_\Phi)\). Thus for onto \(\Phi\) the desired comparison with \(W^\perp\) is equivalent to \(g=0\). Comparison with \(T\) additionally requires \(\rho(W^\perp)=\rho(T)\).

**One-point dual criterion.** Suppose the pivot, cross, support and row hypotheses hold and \(D\) is invertible. It suffices for \(\Psi_{P_0}(X)=Z\) at the base point. Surjectivity persists on a nonempty polynomial open set of updates, so there \(g=0\) by (3), and (4) gives \(\rho(L)\le\rho(T)\). The latter inequality then holds for every update by vanishing of all larger Gram minors. If \(\Phi\) is also onto, the two ranks agree generically. Only the conclusion \(g=0\) on the open set is needed for a shell witness, as proved next. The dual test can itself fail by column dimensions.

### 3.2 Exact generic loss without an alternating-rank computation

Here \(D\) need not be invertible. Identify all one-row spaces inside the same \(2rn\)-dimensional space by erasing the source index. Denote the kernel spaces by \(K_i\) and the initial rows by \(p_{a,j}\). For each \(i\) define
\[
 \begin{aligned}
 F_i&=\langle p_{a,j}:a<r,\ (j,i)\notin Z_a\rangle,\\
 J_i&=\{j:(j,i)\notin Z_r\},\\
 V_i(S)&=F_i+\langle p_{r,j}:j\in S\rangle,\\
 \gamma_i&=\min_{S\subseteq J_i}
 \dim\frac{V_i(S)+K_i+\sum_{j\in S}K_j}{V_i(S)}.
 \end{aligned}                                                           \tag{5}
\]
Then on a common nonempty polynomial open set of invertible last-row updates,
\[
        \dim K_i/(H_P)_i=\gamma_i\quad\text{for all }i,\qquad
        \max_P\dim(K/H_P)=\sum_i\gamma_i.                                \tag{6}
\]
The maximum ranges over invertible updates. In particular (5) computes the exact maximal direct rank difference in (7.1) after subtracting \(c_\Phi\) and multiplying by two.

**Proof.** The allowed row span in \(L_P\) at \(i\) is \(F_i+\langle p_{r,j}+k_j:j\in J_i\rangle\), of fixed dimension \(\dim F_i+|J_i|\) by the odd pivot. Add \(K_i\), then subtract that dimension. To maximize the resulting difference use (2) on the images of \(F p_{r,j}+K_j\) modulo \(F_i+K_i\). Affine choices give the same maximum as linear choices. Indeed a nonzero maximizing minor remains nonzero with every coefficient of \(p_{r,j}\) nonzero by polynomial intersection, then rescale each row. Formula (2) simplifies to (5) since the unperturbed rows are independent. Multiply the chosen minors for every \(i\) by the pivot determinant, nonzero at the origin. Row splitting proves (6). \(\square\)

**Zero-cut criterion over any field.** Draw an edge \(i\to j\) if some row of \(K_i\) has nonzero \((r,j)\) coordinate after odd normalization by \(B_0^{-1}\). Then **every cyclic vertex individually has \(\gamma_i\ge1\)**. This assertion about (5) needs no generic specialization. It uses that odd entries of an update off the diagonal lie in \(Z_r\), as in #78.

Suppose \(\gamma_i=0\) and take a minimizing set \(S_i\). Every row of \(K_i\) and of \(K_j\) for \(j\in S_i\) lies in \(V_i(S_i)\). Normalizing shows that all their last-coordinate edges land in \(S_i\). A cycle through \(i\) would therefore have its predecessor \(k\) in \(S_i\), including in the loop case. Take a witnessing row of \(K_k\) for the edge to \(i\). In its expansion in \(V_i(S_i)\), all terms based away from \(i\) have zero odd entries at vertex \(i\) by the forbidden reverse pattern. The coefficient at \((r,i)\) is nonzero, so the invertible vertex pivot forces a nonzero odd entry at \(i\). For \(k=i\) this contradicts the zero odd diagonal. Otherwise \((k,i)\in Z_r\), contradicting \(k\in S_i\subseteq J_i\). \(\square\)

Consequently, if all \(\gamma_i=0\), it suffices that each positive-excess row has *some* kernel vector with nonzero last projection. The normalized graph has a sink, and such a sink cannot have positive excess. Neither onto evaluation nor an alternating-rank comparison is required. Formula (6) for a common maximizing update still uses an infinite field, or scalar extension. The zero test itself works directly over finite fields.

Equivalently a zero in (5) is a finite containment test. With invertible \(D\), project \(uB_0^{-1}\) onto the forbidden coordinates \((a,j)\) with \((j,i)\in Z_a\). Here zero means that every kernel row reachable from \(i\) along last-coordinate edges, including the initial row, vanishes on those coordinates. In one direction use \(S_i\) as above. Conversely take for \(S_i\) the endpoints of positive-length last-coordinate paths. They lie in \(J_i\), and (1) recovers the whole row from the odd coefficients. Thus (5) also detects paths that end in a forbidden *earlier* coordinate.

**Several updated labels.** The same minimum works for any subset of independently updated tuples. Put all permissible fixed rows into \(F_i\). Index \(J_i\) by the remaining permissible pairs \((a,j)\), replace \(p_{r,j}\) by \(p_{a,j}\), and include \(K_j\) for each chosen pair. Formula (2) applies to these labeled spaces even when directions repeat. In the cycle proof, an edge witnessed at label \(a\) forces its endpoint into the vertex projection of the minimizing set. The predecessor \(k\) therefore has some \((b,k)\) in that set. A nonzero odd entry at \((k,i)\) is forbidden by the update support for **that** label \(b\), giving the same contradiction. This uses #78's support hypothesis for each updated label. The distance table guarantees it for the last label.

**Quantifier check.** The Lean theorem returns a particular update with a cyclic-vertex lower bound on \(\dim K/H_P\). A rank bound there, or on a common open set meeting all nonzero derivative conditions, suffices. A bound on the generic maximum of \(\rho(L_P)\) is equivalent to the uniform bound by minors. A bound at an arbitrary initial point has no such consequence. For example on the \(q+2\) cycle with \(B=D=I,\ C=G=0\), the odd kernel is unrestricted on arcs. Initially \(K=H\), since an arc has no reverse walk through \(q\). After updating the last odd block from \(I\) to \(I+tH_{\rm sh}\) by the unit shift, its normalized last rows have nonzero diagonal generically by the geometric series around the cycle. The other \(r-1\) pure odd arc coordinates stay in \(H_P\), giving exactly \(\gamma_i=1\). Here \(\Phi\) is deficient. This example concerns the direct quotient test.


## 4. Two outcomes on the same graphs

### 4.1 The fully coupled separation

On \(I(n,d)=C_n(1,\ldots,d)\), \(n=qd+1,\ d\ge1\), let \(H\) be the unit forward shift and \(S=H^d\). Work over \(\mathbb Q\). Define
\[
 \begin{array}{ll}
 M_{a1}=S^a,\quad M_{aj}=0\ (j>1), &
 D_{a+1,a}=I\ (a<r),\quad D_{1r}=I,\\
 B=I\text{ except } B_{11}=I+2S,\ B_{12}=-2I,&
 C=BM,\quad G=MD ,
 \end{array}
\]
with other blocks of \(D\) zero. In particular \(C=M\), since the two extra terms cancel. At three this gives
\[
 B=\begin{pmatrix}I+2S&-2I\\0&I\end{pmatrix},\
 C=\begin{pmatrix}S&0\\S^2&0\end{pmatrix},\
 D=\begin{pmatrix}0&I\\I&0\end{pmatrix},\
 G=\begin{pmatrix}0&S\\0&S^2\end{pmatrix}.
\]
Support and cross follow directly. The diagonal vertex pivots are triangular with unit diagonal. The block \(I+2S\) is invertible by \(S^n=I,\ (-2)^n\ne1\). In the kernel \(v_2=\cdots=v_r=0,\ v_1=\sum u_jS^j\). The terms occupy the disjoint intervals \(jd+[1,d]\), all outside \([1,d]\). Thus \(\Phi\) is bijective by zero excess. There are no nontrivial updates.

For \(U_a\in R_a\) the allowed offsets are \(0,\ldots,(q-a-1)d\). In particular \(U_r\) is diagonal. The right image has odd entries \(U_r,U_1,\ldots,U_{r-1}\) and even entries \(S^j U_r\). Each mixed trace has positive offset at most \(qd<n\), so \(\rho(T)=0\). On the left, restrict the first input to \(U_1\), the second to \(V_2\). The cross block is
\[
                  \operatorname{tr}(Y V_2 S^2),\qquad Y=U_1(I+2S).
\]
It reads all entries of \(Y\) at offsets \(d+1,\ldots,(q-2)d+1\), once each, by varying matrix units of \(V_2\). Indeed the complementary offset is \(n-2d-h\) for offset \(h\) in this range. These coordinates are independent since \(Y_{i,i+h}=U_{1;i,i+h}+2U_{1;i,i+h-d}\) is triangular on the lower offsets \(h-d\), solving in descending order. The second input space is isotropic by itself, since its odd and even channels differ. Choosing a nonsingular cross minor gives a nonsingular alternating minor of twice its size, regardless of the first diagonal block. Consequently
\[
         \rho(L)\ge 2n((q-3)d+1)>0=\rho(T),\qquad
         \rho(W^\perp)=\rho(L).
\]
The last equality is #78 with \(K=0=c_\Phi\). This separates the two tests even after normalization and all cross equations.

On the disjoint union with the reverse graph, pair \((P,E)\) with \((E^\top,P^\top)\) block diagonally, transposing each vertex matrix. Transpose followed by exchange of copies sends \(L\) to \(T\) isometrically, including the off-component inputs permitted in \(R\). The doubled evaluation is the direct sum of \(\Phi\) and the transposed negative of \(\Psi_P\), since \(X,Z\) have no cross-component entries. Here (4) forces \(c_\Psi>0\). Thus the rank repair loses surjectivity. Tying updates on both copies also removes the independent row directions used in (6).

### 4.2 Full certificates with genuine updates

For \(I(n,d)\) instead set \(B=D=I\) and \(M_{jj}=S^j\) with the remaining blocks zero. Then \(P=E\) and \(u_jS^j-v_j\) splits the output \(A_{j+1}\) into its last layer and \(A_j\). Thus \(K=0\), the pivots and row tests hold, and the two ranks agree by cyclic trace separately in every slot. This works for \(n>qd\) as well.

Here is a family where the update quantifier is substantial. Take \(b\ge2\) ordered copies of \(\mathbb Z/N\), \(N=mrd,\ m\ge2\). Inside each copy use steps \(1,\ldots,d\). From any earlier copy to **every** later one use steps
\[
                    hrd+[1,d]\pmod N,\qquad 0\le h<m.
\]
Cycles stay in one copy, and \(N>qd\). From a root with \(s\) later copies, the internal ball has offsets \([1,jd]\) through \(q\). In each later copy it has offsets \(hrd+[1,jd]\), since the extra translations add in the subgroup and one jump between copies suffices. The later copy is full at radius \(r\). Therefore \(d_1=\cdots=d_r=(1+ms)d,\ d_q=d\), and the excess is \(msd\).

Use the same diagonal coefficients with \(S\) shifting by \(d\) within every copy. For \(j<r\) the shifted first layer is exactly layer \(j+1\). At \(j=r\) the internal part is still bijective, while the even variable already covers every later copy. The kernel consists of arbitrary last odd matrices \(U\) on the forward cross-copy arcs with last even matrix \(US^r\). This proves surjectivity and row injectivity. Every update replaces just the last pair by \((I+U,(I+U)S^r)\). The matrix \(U\) is strictly upper block triangular and \(R_r\) is upper block triangular with unrestricted strictly upper blocks. Thus \(R_r(I+U)=R_r\), by the finite inverse series, and the entire left image is unchanged. Base rank equality follows slot by slot. This verifies **all** hypotheses of the Lean criterion for every update. The last copy supplies the zero-excess rows. It is a reducible graph family, so it does not establish the certificate on a strong strict core.

The rank separation also survives **nontrivial updates**. Take a disjoint union of this family with §4.1 and use their block-diagonal coefficients. The only updates come from the ordered copies. The evaluation and row tests split by component. In the trace ranks there is an additional orthogonal summand of off-component matrices in both directions. All input positions there are permitted. The ambient alternating form is perfect on this summand by opposite matrix units. The two images there are orthogonal by cross vanishing and each has half the ambient dimension by its odd pivot, so they are mutual orthogonal complements of equal rank. Hence the difference of ranks is exactly the difference from §4.1 for **every** update. This extension isolates the effect of nonzero \(K\) without claiming that the rank separation arises in the same strong component as the positive rows.

## 5. The exact obstruction to row injectivity and a signed construction

### 5.1 A necessary cut, exact at three

For any coupled pair with invertible \(B\), choose a row vector \(y\) supported in \(S\subseteq O_i\) and take \(x=yP^1\). It is in the unrestricted kernel with zero normalized last projection. Odd slot 2 uses only a diagonal block, higher odd slots vanish, and even slots \(j\ge2\) lie in \(A_2(i)\). Only odd and even slot 1 can escape \(X_i\), each in \(O(S)\setminus O_i\). Independence of the rows of \(B\) gives the necessary cut
\[
                    |S|\le 2|O(S)\setminus O_i|.                         \tag{7}
\]
For instance take the balanced independent blowup of \(C_{q+1}\) by \(d\ge2\) and add one internal arc \(i\to j\) in one fiber. Any cycle still uses at least \(q+1\) transitions. Only the tail gains an extra point in each positive ball, hence has excess \(q-1\) while the others are tight. The singleton \(\{j\}\) violates (7). A fiber of size \(m\) followed by one of size one gives the independent obstruction \(m\le2\) for a root immediately before the large fiber.

For \(q=3\), (7) is **also sufficient** for supported coupling with both pivots and row injectivity, without assuming onto evaluation. This is the first case of the following construction.

### 5.2 The two-copy construction

For each \(i\) take \(r-1\) labeled copies of \(O_i\). A request \((a,k)\), \(1\le a<r\), can use either copy of any vertex of \(B_a(k)\setminus O_i\). Suppose each such system has an injective matching. Choose independent coefficient matrices \(N_a,C_a\) supported on \(A_a\). Use
\[
 \begin{array}{c|cc}
 &\text{odd}&\text{even}\\ \hline
 P^a,\ a<r &N_a\text{ in 1},\ I\text{ in }a+1&C_a\text{ in 1}\\
 P^r & I\text{ in 1}&0\\
 E^a,\ a<r&I\text{ in }a+1&0\\
 E^r&I\text{ in 1}&C_a\text{ in }a+1\ (a<r).
 \end{array}                                                             \tag{8}
\]
Unlisted entries vanish. Only the two occurrences of \(C_a\) need cancellation in cross vanishing. Both odd stacks are invertible by elimination, with permutation diagonal pivots. A kernel row with zero last projection is a prefix combination with coefficients \(y_a\) supported on \(O_i\) by its odd slots \(a+1\). Its odd and even first slots outside \(O_i\) are \(\sum y_aN_a,\sum y_aC_a\). The matching gives a full-column minor with distinct variables at all allowed positions for each row. Simultaneous nonvanishing proves row injectivity. At three the matching condition is precisely (7) by Hall. In (8) the last output cannot hit layer \(q\), and the arbitrary first odd input belongs to \(K\). This records exactly where this construction stops.

**Diagonal-pivot obstruction.** If both odd arrays have only vertex-diagonal blocks and all vertices have predecessors, row injectivity and cross vanishing force
\[
                    |A_{t+1}(i)|\ge(t+1)d_1(i)\quad (1\le t<r).          \tag{9}
\]
Indeed row injectivity on even-only inputs supported on one arc forces each numeric \(D(k,k)\) to be invertible. Combine the first \(t\) tuple rows with coefficients on \(O_i\). The odd entries fit \(X_i\), and the evens lie in \(A_{t+1}(i)\). At distance \(\ell\ge2\) the forbidden evens are \(v_1,\ldots,v_{\ell-1}\). The first \(\ell-2\) output equations have zero odd contribution there and involve only these evens by the Hessenberg support of \(D\). Their columns are independent. Thus killing the forbidden evens costs at most one constraint per such endpoint. The \(t d_1\) coefficients must inject into these constraints, proving (9). With \(t=r-1\), #77 gives a row with \(d_q\ge d_1\), so this class already forces a shell witness. At three just the first odd row of \(P\) being vertex-diagonal suffices, since only one even slot can escape.

### 5.3 Signed CH minimality supplies every matching in (8)

Suppose a weighted CH failure exists. Choose a vertex-minimal induced failure over all nonnegative weights. Put \(J=\mathbf1\mathbf1^\top\). By [SignedSupport #21](../../../../DATG/Core/SignedSupport.lean) and [the CH signed equivalence](../../../../DATG/Targets/CH/SignedInverseAndStability.lean), \(I+qA-J\) has nonnegative inverse. Thus its inverse applied to \(\mathbf1\), scaled to integers, gives \(w>0\) with
\[
                  w_i+q w(O_i)=C>w(V)\quad\text{for every }i.             \tag{10}
\]
Every nonempty proper induced graph passes weighted CH. These facts are the only minimality inputs below. In particular, the sign for failure is **positive** for \(I+qA-J\).

Put \(\alpha=(q-1)/q\). For a nonempty proper set \(R\), choose a witness \(v\) inside it. Subtract \(w_v+q w(O_v\cap R)\le w(R)\) from (10). Then
\[
              w(B_1[R])\ge C-\alpha(C-w(R)).
\]
Starting at nonempty \(S\subseteq O_i\), through \(t\le r\) the balls avoid \(i\). Iteration with \(s=w(S)\), \(W=w(O_i)\) gives
\[
 w(B_t[S]\setminus O_i)
 \ge (1-\alpha^t)C-W+\alpha^t s
 > \frac{q-1}{q-1+t}\big((t-1)W+s\big).                                  \tag{11}
\]
For the strict bound use \(C>qW\) and \(\alpha^t\le(q-1)/(q-1+t)\) by the binomial inequality, with \(s-qW<0\).

Blow every vertex up into \(w_v\) independent twins with complete joins. A positive ball consists of whole endpoint groups, since walks lift and cannot return through \(q\). For any nonempty subset of requests take its largest used label \(t\) and let \(S\) be the original vertices represented there. Demand is at most \((t-1)W+s\). Outside \(O_i\), all endpoints in (11) are accessible as whole groups from the selected copies. Twice (11) dominates demand, even allowing \(t=r\). Hall proves the assertion. Thus **cross, pivots and row injectivity hold together on this canonical lift of a hypothetical CH failure**. The same calculation applies to strictly positive integer weights with equal loads satisfying the proper induced inequalities, including \(C=w(V)\).

A consequence without coefficient choices is a **weighted CH exclusion by fractional covers**. In a minimal failure, for every \(i\) and \(1\le t\le r\), any fractional cover of \(A_{t+1}(i)\setminus O_i\) by open out-neighborhoods has cost strictly greater than
\[
                          (q-1)(1-\alpha^t).                             \tag{12}
\]
Indeed (11)'s first inequality at \(S=O_i\) gives at least \((1-\alpha^t)(C-W)\), which exceeds \((1-\alpha^t)(q-1)C/q\). Each covering row weighs less than \(C/q\). Consequently if every nonempty induced subgraph has a sink or some \(i,t\) with a cover of cost at most (12), hereditary weighted CH holds by minimality. At \(t=2\) the bound exceeds one for all \(q\ge3\), so containment of the second and third layers together in one out-neighborhood suffices at the selected vertex of each subgraph. This is a structural exclusion, with no assertion that a cheap cover always exists.


## 6. Independent genericity fails on the failure side

### 6.1 A first-tuple test

Fix a vertex \(i\) in an independent integer blowup. Set the early \(E^a\) to the pure odd pivots in (8). In \(E^r\) use independent entries of \(B_r\) in odd slot 1 and all even slots, zero elsewhere. Call this the anchored specialization. It forces the evens of \(P^1\) in slots \(2,\ldots,r\) to vanish. The remaining row variables are two copies of \(O_i\), plus three diagonal variables (odd 1, odd 2, even 1). Each neighbor slot at \(k\) can use \(B_r(k)\), each diagonal slot can use \(B_r(i)\). If this system matches injectively, the corresponding minor has a monomial occurring once. Thus the whole first row kernel is zero, generically even in the original larger coefficient space. This argument uses the full row equations, including the diagonal output.

Here and below an estimate for a set of **whole** neighbor groups passes to partial groups with a loss of at most one endpoint per omitted twin. Positive walks starting at a chosen twin cover the same groups as from its siblings. Only a stationary step may be lost.

On sufficiently large multiples of the lift (10), every nonempty collection of neighbor groups of mass \(s\le W\) has
\[
 w(B_r[S])-2s\ \ge\ (1-\alpha^r)C-(2-\alpha^r)s>0 .
\]
Indeed \((q-1)(1-\alpha^r)>1\), already true at exponent two. Scale so that every such surplus is at least three and \(|B_r(i)|\ge3\). Partial groups retain the surplus against twice their size. Hall now matches the two copies and all three diagonals in every row. Hence independent generic \(E\) forces \(P^1=0\) **on the same CH lifts where (8) gives coupled pivots**.

### 6.2 A separate minimal shell reduction

Assume there is a strict weighted shell failure. Among such graphs minimize first the number of vertices, then arcs, allowing weights to vary. A sink strong component would itself fail with the restricted weights, so the graph is strong and nontrivial. Put
\[
                        L=qA-A_q,\quad B_*=L^{-1},\quad x=B_*\mathbf1.
\]
The reach matrix here is the positive-ball indicator. A principal strict witness would give one on the induced graph since reachability can only shrink. Thus the minimal positive support theorem of #21 gives \(B_*\ge0\) and \(x>0\), rational. For every \(S\subsetneq O_i\),
\[
         (\mathbf1_{B_r[S]}^\top-q\mathbf1_S^\top)B_*\ \ge\ 0
                         \quad\text{entrywise}.                          \tag{13}
\]
Otherwise take the offending column plus a sufficiently small positive multiple of \(x\), and retain only \(S\) in row \(i\). The new \(q\)-ball there lies in \(B_r[S]\), and every other row can only gain slack. This contradicts arc minimality. For the full group, the left side is \(-e_i^\top\). Every column \(B_*e_j\) therefore balances the \(q\)-copy Hall problem exactly at all \(i\ne j\), with full deficit one at \(j\). These are simultaneous inequalities for the entire cone \(B_*\mathbb R_{\ge0}^n\).

They also hold in reverse with \(B_*^\top\). The transpose gives a strict reverse witness. If a smaller reverse graph obtained by deletion or induction failed, take a minimal principal positive support of its shell matrix, transpose the resulting nonnegative inverse, then induce that support in the forward graph with the corresponding deletions. Shrinking positive balls preserves the resulting strict witness, contradicting the choice of graph.

Two useful estimates at this normalization are
\[
                 x_h\ge1/(q-1),\qquad (q-2)x(O_i)>1.                    \tag{14}
\]
For the first, delete a single successor \(h\) from \(O_j\) in (13). Subtract the full-group equation to get \(q(B_*)_{hj}\ge1\), plus the mass in column \(j\) of all endpoints lost. Two parents give \(x_h\ge2/q\). With a unique parent \(j\), \(h\) itself is lost, since a second route must revisit \(j\). This gives \((q-1)(B_*)_{hj}\ge1\).

For the second estimate, if \(i\) has just one successor \(k\), then
\[
              (q-1)x_k=1+x(A_{q-1}(k))\ge2
\]
by a walk with \(q-1\) distinct subsequent vertices. This suffices for \(q\ge4\). At three, equality \(x_k=1\) would force \(A_2(k)\) to consist of the next two vertices \(\ell,h\) of a path, each of weight \(1/2\). Both have unique parents. Thus \(k\) has only successor \(\ell\), which would give \(x_\ell\ge1\). With at least two successors the first estimate suffices except possibly at three with exactly two of weight \(1/2\). Both have unique parent \(i\), hence neither sends to the other. Layers 2 and 3 are nonempty, since a predecessor on a path back to \(i\) is at distance at least three. Their total weight is \(3x(O_i)-1-x(O_i)=1\). Each is a singleton of weight \(1/2\), yet the point in layer 2 has both successors of \(i\) as parents. This proves (14).

### 6.3 What can be made generic simultaneously

Take a sufficiently divisible integer scale \(N\) so that the fibers have sizes \(N x_h\), \(m=N/r\) is integral, and all strict surpluses used below have room for three coordinates. On the resulting graph every source copy has excess **exactly \(N\)**. Write \(d\) for its new outdegree. In the anchored specialization the early even inputs \(v_{a+1}\) cover the early equations by identity. The final equation uses \(q\) labeled slots per neighbor, all the odds and \(v_1\), to reach \(A_q(i)\).

Delete any \(N\) of these slots leaving at least one slot per neighbor copy. The remaining system has a perfect matching. For a proper subset of whole original groups (13) gives at least \(q\) times its size in endpoints. For the full set the sizes are equal after deletion. Restriction to partial groups preserves Hall since removing a whole surviving twin's slots costs at least one slot and loses at most one endpoint. Testing all surviving slots of the represented neighbors suffices. A positive row therefore has many full minors even with the stationary-step restriction.

Use the following **prescribed pivot family**, independent of \(E\). For \(a<r\) put \(-M_a,I\) in odd slots \(a,a+1\), with \(M_a\) supported on arcs. Put \(I\) in odd slot 1 of the last row. Elimination gives both pivots and the normalized last projection
\[
                    u_1+u_2M_1+\cdots+u_rM_{r-1}\cdots M_1 .           \tag{15}
\]
To exhibit a full augmented minor at one source, reserve the same \(m\) copies of a single original neighbor in every odd label, leaving the \(v_1\) slots. Realize the matching on the remaining slots by a permutation minor, setting other final coefficients to zero in this row calculation. The row kernel is exactly the reserved odd coordinates. Along a directed path beginning at that neighbor and visiting \(r\) distinct vertices, select \(m\) twins at each vertex by (14). Use a common partial shift for all \(M_a\) along these lists. The \(r\) groups in (15) land in disjoint fibers. This proves a nonzero augmented minor. The specializations may vary by row because the product of the resulting nonzero polynomials is nonzero.

At the same time the first-tuple test succeeds. On any proper nonempty group set (13) gives \(q\) copies against demand two, with surplus at least three after scaling. On the full set the surplus is \((q-2)d-N>0\) by (14). The three diagonal slots alone have sufficient endpoints. Thus there is a common nonempty polynomial open set with onto \(\Phi\), the augmented row test using (15), and **no nonzero supported first tuple**. The independent pivot is not cross-compatible. This proves the failure-side obstruction without inferring it from an equality graph. It also specifies which minors survive on the smaller anchored family.

**Size of the exceptional locus.** There is a stronger statement requiring only positive rational weights on a sinkless graph. Perturb them to avoid the finitely many hyperplanes \(w(L_2(i))=w(O_i)\), preserving any strict row failures by continuity. These are proper hyperplanes by disjointness and nonempty \(O_i\). By #77 some \(i\) has \(w(L_2(i))>w(O_i)\). On the scale-\(N\) twin lift write \(m_i\) for its fiber size, \(d\) for the degree there and \(b_a=|A_a(i)|\) on copies. In the independent \(E\)-space the Zariski closure of the pivot-compatible locus has codimension at least
\[
             m_i\left(\sum_{a=1}^r(1+b_a)-q(1+d)\right)=\Omega(N^2).    \tag{16}
\]
Indeed a row of \(P^1\) has \(q(1+d)+1\) entries. Normalize a nonzero diagonal odd entry to one, possible by the vertex pivot, with only two chart choices. For each \(a\) and each endpoint of \(B_a\) at that source, solve the corresponding cross equation for the entry of the matching even block of \(E^a\) at the source. These entries occur with coefficient one and nowhere else among those equations. Distinct root twins do not enter one another's off-diagonal supports. All these coordinates can therefore be recovered polynomially from the others and the normalized row parameters, ignoring any remaining equations. An image parametrized by \(k\) scalars has closure of dimension at most \(k\), since its coordinate functions have transcendence degree at most \(k\). A finite union of charts takes the maximum dimension. This proves the bound. Finally \(b_a\ge d+d_2\) for \(a\ge2\), so the parenthesis is at least \((r-1)d_2-d-1\), growing linearly. The perturbation in (16) need not preserve the equalities used in (14)–(15).


## 7. One pair over a coefficient algebra

### 7.1 What survives truncation

Let \(R=F[t]/(t^m)\), \(m\ge1\), and let \(\lambda\) extract the coefficient of \(t^{m-1}\). On pairs of \(n\)-square matrices over \(R\) take
\[
       \omega((u,v),(u',v'))=\lambda\operatorname{tr}(uv'-vu').
\]
The dimension over \(F\) is \(2mn^2\). Trace cyclicity gives alternation even in characteristic two. Opposite matrix units and the complementary grades \(k,m-1-k\) give a perfect pairing. The functional is a Frobenius functional, distinct from the trace of the regular representation, which need not be nondegenerate. The same proof works for any commutative finite-dimensional Frobenius algebra with its defining functional. The single-pair pullbacks on a common coefficient input space agree up to sign for identical pairs by cyclic rotation. The matrix condition for a self-pair \((C,D)\) is \(CD=DC\).

Use \(u_k\in A_1,\ v_k\in A_{k+1},\ Z_k=A_{k+2}\) at grades \(0\le k<m\). The excess is \((m+1)d_1-|A_{m+1}|\). Thus the natural length for the stated target is **\(m=q-1\)**. At \(m=q\) this shift of indices requires one more girth step. On the \(q+1\) cycle an odd unit on an arc and an even top-grade unit on the reverse \(q\)-path have nonzero pairing. At \(m=q-1\) isotropy follows from \(1+(k+1)\le q\), and both coefficient arrays may use \(B_{k+1}\) at grade \(k\). Each product landing in grade \(h\) then fits \(A_{h+2}\) by concatenation. The same holds for two inputs.

There is little freedom in the length for this choice of odd support. Suppose a unital algebra has a common basis of \(m\) slots, odd \(A_1\), even \(A_{f_j}\), output \(A_{h_j}\), all radii positive through \(q\). Require universal bracket closure on inputs and excess \(c(qd_1-|A_q|)\), \(c>0\). Multiplying by the unit in the odd slot on a directed path gives \(h_j\ge f_j+1\). The length-\(q\) path has zero excess at its start, hence equality term by term. Comparing coefficients of the ball sizes (test paths of each length) now gives each radius \(1,\ldots,q-1\) exactly \(c\) times among the \(f_j\), and \(m=c(q-1)\). Indeed the last output has multiplicity \(c\) and the intervening multiplicities telescope. Testing products of basis units in either order shows that the spans with \(f_j\ge s\) are two-sided ideals, since every output component must have \(h\ge s+1\). In particular \(m=q\) cannot work with these hypotheses, and wrapping \(t^m\) to a nonzero scalar breaks the required flag.

The graded map \(\Phi(u,v)=uD-vC\) is lower triangular by output grade. At any grade cut \(1\le s<m\), comparison of the first \(s\) outputs and of inputs supported in the tail gives respectively
\[
 c_{\Phi,i}\ge (|A_{s+1}(i)|-(s+1)d_1(i))_+,\qquad
 \dim(K_i\cap t^s R^{2n})\ge
 ((q-s)d_1(i)-|A_q(i)|+|A_{s+1}(i)|)_+ .                                \tag{17}
\]
Here \(m=q-1\) and \(z_+=\max(z,0)\). These are the corresponding coordinate dimension differences, since a tail input cannot reach a prefix output. At \(s=1\), surjectivity forces \(d_2\le d_1\) everywhere. By #77 equality holds somewhere. At that row the grade-zero evaluation is bijective, so **the entire kernel there vanishes modulo \(t\)**. Under strict failure it is nonzero.

For a matrix \(P(t)\) the ordinary determinant of its regular representation is \(\det_F(P(0))^m\), by block triangularity. Even just taking \(\det_F(P(0))\) misses that entire row. Inside \(R\) the determinant derivative in an invertible single-row update is still \(\det_R P\) times the normalized diagonal entry, by multilinearity. But a cycle product of total valuation at least \(m\) is zero. The distinct scalar row parameters cannot revive it.

For comparison, work over \(\mathbb Q\) in the next two examples. On the tight interval take \(C_0=I+2S,\ D_0=I\), higher coefficients commuting polynomials in \(S\) within support. Put \(P=E=(C,D)\). Each diagonal map \(u_k-v_k(I+2S)\) is bijective. Starting with the highest \(d\) output offsets forces the last \(d\) coefficients of \(v_k\) to vanish in the kernel, and descending in blocks forces all the others, then \(u_k=0\). Dimensions agree. The verifier also uses a base cycle of \(2r\) blocks of size \(d\), complete joins to the next block, and an extra source entering two opposite blocks. Use \(S\) shifting one block along a fixed matching, zero on the source, and only constant coefficients. At that source the two strings of blocks are disjoint up to radius \(r\). All earlier maps are bijective by the same descending argument, and the last even input covers the base with invertible \(I+2S\). The last kernel has dimension \(2d\), entirely invisible at grade zero.

### 7.2 A field boundary for the support argument

For any finite-dimensional commutative Frobenius algebra \(R\) over \(F\) which is not a field, choose nonzero \(a,b\) with \(ab=0\). Such elements exist since injective multiplication in finite dimension would be surjective. On any directed even cycle of length at least four take the matrix space \(S_0\) with entries in \(Ra,Rb\) alternately on successive edges and zero elsewhere. Then \(S_0 S_0=0\). Put
\[
             X=S_0\oplus S_0,\qquad Z=S_0,\qquad P_0=E=(I,I).
\]
All bracket inclusions hold, \(X\) is isotropic, and \(\Phi(u,v)=u-v\) is onto. The kernel is the diagonal copy of \(S_0\) with injective full odd projection. Every row has positive excess. Every update is \((I+U,I+U)\) with \(U\in S_0\), both pivots invertible, and both images isotropic. Also \(S_0\subseteq Z^\perp\) and \(V(I+U)=V\) for \(V\in S_0\), so \(K=H_P\). Nevertheless the entrywise normalized support is the full cycle. In the determinant of \(I+U\) the only possible nonidentity cycle term vanishes. This works even for \(F\times F\) with the complementary idempotents. It refutes the unrestricted ring version with coefficient-subspace supports. It is not a distance-graph counterexample.

More generally take any finite commutative unital coefficient algebra and arbitrary positive cumulative radii for odd, even and output basis slots, possibly in different bases. Suppose universal bracket closure holds with output radii at most \(q\). Over an algebraic closure take any character \(\chi\). Let \(a,b,h\) be the maximum radii among basis elements on which it is nonzero in the three spaces respectively. The projected spaces are exactly \(A_a,A_b,A_h\), by nesting. Products of the maximizing input elements have nonzero character, so a path shows \(h\ge a+b\). If \(\Phi\) is onto, the projected map is onto and
\[
                    |A_h(i)|\le |A_a(i)|+|A_b(i)| .
\]
The #77 interval witness gives \(|A_{a+b}|\ge |A_a|+|A_b|\) at some row. Equality there forces the whole projected kernel to vanish. Each character therefore has a sink, potentially a different one. The regular determinant factors into these character determinants with multiplicity. Indeed commuting multiplications have a common eigenvector over an algebraic closure (restrict successively to invariant eigenspaces), and induction on the quotient triangularizes them. Each diagonal coefficient is a unital multiplicative functional. A local split algebra has only one character. With several characters, the preceding zero-product example explains the obstruction to merging their supports.

## 8. Full matrix coefficients and arbitrary exact layers

The next result addresses a different repair, hiding the channels in one matrix algebra so that cyclic trace again gives the single-pair rank symmetry.

**Rigidity theorem.** Let \(M=M_m(F)\). At exact vertex distance \(j=1,\ldots,q\) allow arbitrary coefficient subspaces \(U_j,V_j,W_j\subseteq M\) for odd, even and output coordinates. Different entries vary independently. Assume both input families span \(M\), and use zero outside those distances. For \(q\ge3\) there is no such table satisfying, on every \(QFree(q)\) graph,
\[
               [X,X]\subseteq Z,\qquad
               \dim X_i-\dim Z_i=c(qd_1(i)-|A_q(i)|),\quad c>0.          \tag{18}
\]
No common matrix-unit basis, ordering of the subspaces, or degree cap is assumed. This theorem concerns full multiplication and full input updates. Restricted updates, coupled entry constraints and non-full input spans require separate arguments.

**Proof, step 1.** Two consecutive directed segments of lengths \(i,j\), with a separate shortcut of length \(\ell\le i+j\) between the outer endpoints, realize those segment distances and outer distance \(\ell\) in a DAG. Thus \(U_iV_j,V_iU_j\subseteq W_\ell\), putting \(W_\ell=0\) beyond \(q\). Take descending hulls \(\widehat U_i=\sum_{k\ge i}U_k,\widehat V_i=\sum_{k\ge i}V_k\), and \(\widehat W_i=\bigcap_{k\le i}W_k\). The products still fit \(\widehat W_{i+j}\) in both orders. All three flags start at \(M\), for \(W_1\) by the spanning assumption and \(M M=M\). Choose adapted bases \(e_i,f_i,g_i\) of \(M\) with respective radii \(a_i,b_i,h_i\), the last indices at which they belong to the flags. Each list now has \(m^2\) entries. At the start of a length-\(q\) path the right side of (18) vanishes. Hulls can only increase input dimensions and decrease outputs. Consequently
\[
                  \sum a_i+\sum b_i\ \ge\ \sum h_i .                    \tag{19}
\]

**Step 2, volume inequality.** Enlarge the scalar field to \(K=F(u_i,v_i)\) in independent indeterminates, use \(\mathcal O=K[[t]]\), and use full lattices over this power series ring in \(M_m(K((t)))\). Let \(\mu\) be minus the valuation of the determinant of a lattice basis in matrix-unit coordinates. For nested lattices the smaller has smaller or equal \(\mu\), with equality precisely for identical lattices. Indeed the change matrix has entries in \(\mathcal O\) and determinant a unit precisely in the equality case. Define
\[
 \mathcal A=\sum_i\mathcal O\,t^{-a_i}e_i,\quad
 \mathcal B=\sum_i\mathcal O\,t^{-b_i}f_i,\quad
 \mathcal C=\sum_i\mathcal O\,t^{-h_i}g_i .
\]
Their volumes are the three sums. Both product orders of the input lattices lie in \(\mathcal C\) by step 1.

For \(X=\sum z_i e_i\) let \(f=\det X\) and \(D\) be its highest weighted degree with weights \(a_i\). We claim \(mD\ge\sum a_i\) in every characteristic. In the rational function field form
\[
 Q_{ij}=\frac{f f_{ij}-f_i f_j}{f^2}
        =-\operatorname{tr}(X^{-1}e_iX^{-1}e_j),
\]
where subscripts denote formal derivatives. The identity follows by differentiating \(f_i/f=\operatorname{tr}(X^{-1}e_i)\), itself the cofactor formula. The determinant of \(Q\) is a nonzero constant times \(f^{-2m}\), since the trace pairing is perfect and \(Y\mapsto X^{-1}YX^{-1}\) has determinant \(f^{-2m}\) by acting on columns and rows. Each \(Q_{ij}\) has weighted degree at most \(-a_i-a_j\) (numerator degree minus denominator degree). Comparing determinants yields \(-2mD\le-2\sum a_i\), as claimed.

Now \(x=\sum u_i t^{-a_i}e_i\) has determinant of valuation \(-D\) by algebraic independence. Hence
\[
 \mu(\mathcal C)\ \ge\ \mu(x\mathcal B)
       =mD+\mu(\mathcal B)\ \ge\ \mu(\mathcal A)+\mu(\mathcal B).
\]
By (19) equality holds throughout. All original flags already equal their hulls by equality of the sums of dimensions. Using the reverse product and the same argument for \(y=\sum v_i t^{-b_i}f_i\) gives
\[
        x\mathcal B=\mathcal Bx=\mathcal Ay=y\mathcal A=\mathcal C .
\]

**Step 3, classification at equality.** Set \(\Lambda=x^{-1}\mathcal A=\mathcal B y^{-1}\). It contains the identity and has \(\mu=0\). Since \(x\Lambda^2y\subseteq\mathcal A\mathcal B\subseteq x\Lambda y\), it satisfies \(\Lambda^2\subseteq\Lambda\). The lattice \(L=\Lambda\mathcal O^m\) satisfies \(\Lambda\subseteq\operatorname{End}_{\mathcal O}(L)\). The latter has volume zero as a conjugate of \(M_m(\mathcal O)\), so equality holds. Here a lattice has a basis over \(\mathcal O\) by elementary pivot elimination, choosing a least valuation entry and clearing its row and column recursively after a common rescaling.

Since \(\mathcal C=\mathcal Bx=y\mathcal A\), it is stable under left and right multiplication by \(\Lambda\). From \(\mathcal C=x\Lambda y\) this gives \(x^{-1}\Lambda x\subseteq\Lambda\) and \(y\Lambda y^{-1}\subseteq\Lambda\), both equalities by volume. Thus \(xL,yL\) are \(\Lambda\)-stable. In a basis of \(L\), matrix units force every stable lattice to have identical fractional ideals in every coordinate. Hence \(xL=t^{-s}L,\ yL=t^{-u}L\) for integers \(s,u\), and
\[
       \mathcal A=t^{-s}\Lambda,\quad\mathcal B=t^{-u}\Lambda,\quad
       \mathcal C=t^{-(s+u)}\Lambda .
\]
Write \(L=g\,\operatorname{diag}(t^{-p_i})\mathcal O^m\) with \(g\) invertible over \(\mathcal O\), by the same pivot elimination. In the common conjugated matrix units the three radius multisets are
\[
             s+p_i-p_j,\qquad u+p_i-p_j,\qquad s+u+p_i-p_j.              \tag{20}
\]
Indeed reducing \(t^k\mathcal A\cap M_m(\mathcal O)\) modulo \(t\) recovers exactly the span of radius at least \(k\), and similarly for the other two lattices. This verifies the filtration claim even for the original unrelated bases.

**Step 4, contradiction.** Testing paths of lengths \(1,\ldots,q\) and differencing the resulting flag dimensions gives
\[
 \sum_i(z^{a_i}+z^{b_i}-z^{h_i})=c(qz-z^q).
\]
With \(\Delta=\max p_i-\min p_i\), positivity gives \(s,u>\Delta\). The largest exponent \(s+u+\Delta\) has negative coefficient of magnitude the number of ordered pairs attaining \(\Delta\). The smallest, \(\min(s,u)-\Delta\), has positive coefficient of that magnitude or twice it, since reversing pairs exchanges the two extremes. The required ratio is \(q>2\). \(\square\)

**Empty matrix-unit slots.** There is a sharp qualification if radii zero are permitted and one additionally requires the multiplication inequalities even at those slots. In a matrix-unit table these are
\(h_{ik}\ge a_{ij}+b_{jk},\,b_{ij}+a_{jk}\) for all triples. The length-\(q\) path gives equality on summing, hence equality termwise. Taking intermediate index \(i\) or \(k\) gives constant diagonals \(s,u\), the same differences \(a_{ij}-s=b_{ij}-u\), and additivity of these differences, giving (20) directly. Assume \(s\le u\). If \(s=0\) then \(\Delta=0\) and the positive-degree excess vanishes. Otherwise the coefficient of \(z^u\) is positive, since the number of equal-potential pairs strictly exceeds that at nonzero difference \(s\) (apply Cauchy–Schwarz to the finite multiplicity sequence and its translate). The polynomial identity on **positive** degrees forces \(u=s=1\), then \(\Delta=1,\ q=3\). The two levels must have equal multiplicities since the degree-two coefficient is \(2k\ell-k^2-\ell^2\) for multiplicities \(k,\ell\). Up to order the prototype is
\[
                    a=b=\begin{pmatrix}1&0\\2&1\end{pmatrix},
              \qquad h=\begin{pmatrix}2&1\\3&2\end{pmatrix}.
\]
Right evaluation preserves the internal source index. For a low source of multiplicity class \(k=\ell\) each individual internal row has \(2k d_1\) inputs against \(k(|A_2|+d_1)\) outputs, a shortage of \(k d_2\). This exceptional table cannot be onto where the second layer is nonempty.


**Allowing reverse distances.** In the full-span matrix model one can also permit independent forward and backward layers, with output zero on incomparable pairs. Write \(U_+,U_-,V_+,V_-\) for the spans in each direction. A directed fork with two incomparable leaves and prescribed arm lengths forces \(U_+V_-=V_-U_+=U_-V_+=V_+U_-=0\) by testing both products, using the reverse fork as needed. Decompose \(1=v_++v_-\) in the even spans. Left and right multiplication by \(v_+\) both act identically on \(U_+\) and as zero on \(U_-\). As these span the algebra together, \(v_+\) is a central idempotent. In a full matrix algebra it is zero or one, as is seen by commuting with the matrix units. Thus both inputs are wholly forward or wholly backward. Wholly backward inputs fail (18) at the source of a single arc. In the forward case the sink of a path forces all backward output spaces to vanish, returning to the theorem. This argument needs no common basis. It leaves open a system that assigns coefficients to incomparable pairs or couples different entries.

## 9. Interpretation, exact replay and formalization

### What remains for CH

On the canonical CH lift of §5.3 consider any choice of \(E\) with invertible \(D\). The three tests of §2.2 decide the existence of cross-compatible pivots and row injectivity. For such a choice of rows \(p_{a,j}\), the remaining direct condition is
\[
 \forall i\ \exists S_i\subseteq J_i:\quad
 K_i+\sum_{j\in S_i}K_j\ \subseteq\
 F_i+\langle p_{r,j}:j\in S_i\rangle.                                   \tag{21}
\]
This is exactly zero generic quotient loss, with no quantification over perturbations. Under the row test it contradicts a strict failure by §3.2. It is a sufficient route to CH. It is not asserted necessary for CH on a given graph. In (8) the normalized graph contains every original arc, so (21) fails at every cyclic vertex. In §4.1 it holds trivially, even though comparing to \(T\) fails. The unresolved issue is to make (21) and row separation hold on **the same** supported coupling at failure. Neither independent genericity nor a change of scalar algebra as in §§7–8 supplies it.

For a stationary comparison, on the residual example \(H=C_{4q+1}(1,3,4)\) the uniform probability \(\pi\) is stationary for the uniform outgoing walk and
\[
                 \pi^\top(I+qA-J)=-q\pi^\top .
\]
Thus it separates every nonnegative demand on \(H\), despite the residual obstruction for the pair with the unit cycle. More generally any probability with nonpositive left signed load suffices by averaging. A minimal CH failure has \(w\) as in (10), so **no** probability can have that sign there, since its dot product with the signed load of \(w\) is positive. Rectangular blocks of sizes \(w_i\times w_j\) in §5 simply express the clone calculation with trace against the reverse block. A positive scalar change of basis cannot change its ranks. The reach and matching tests use Boolean supports. In the language of [IncidenceMoments #57](../../../../DATG/Core/IncidenceMoments.lean), the number of two-step middles is \((A^2)_{ij}\). Its positivity can coincide with \(A_{ij}=1\) but never with \(A_{ji}=1\) under \(QFree(3)\). The proofs here do not replace support size by multiplicity or assume a sign for an unrestricted quadratic in [StationaryQuadratic #27](../../../../DATG/Core/StationaryQuadratic.lean).

### Exact replay

Run from the repository root with

~~~sh
python3 -u -B -W error tools/audit_zero_float.py studies/targets/ch/astra164_symplectic_distance_channel_ch/verify_astra164.py
~~~

The script uses seed 164, rational elimination for the small certificates and \(p=1000003\) for the larger matrices. It also checks nondegeneracy in characteristic two. A modular rank is a rank over that field. A displayed nonzero minor can certify a lower bound in characteristic zero for integer data, but a sampled rank deficiency does not prove an upper bound over \(\mathbb Q\). Universal claims above use proofs.

For the separated coefficients of §4.1 the measured \((\rho(L),\rho(T))\) are

| \(q\) | \(d=1\) | \(d=2\) | \(d=3\) | \(d=4\) |
|---|---|---|---|---|
| 3 | (8,0) | (14,0) | (20,0) | (26,0) |
| 4 | (20,0) | (54,0) | (116,0) | (202,0) |
| 5 | (36,0) | (110,0) | (238,0) | (418,0) |

The replay solves for \(W^\perp\) directly on the small cases. The ordered-copy family at \((q,d,m,b)=(3,2,2,3)\) has first row dimensions and ranks \((50,42,42,50)\), last row \((10,10,10,10)\), and common trace rank 18 before and after the sampled update. The four entries mean \((\dim X_i,\dim Z_i,\operatorname{rank}\Phi_i,\operatorname{rank}(\Phi_i,\text{last projection}))\).

The off-component rank cancellation is checked on the disjoint unions before and after updates. The three Rado tests are checked over \(\mathbb Q\) on \(C_4\). The verifier also enumerates all \(2^{10}\) choices of which of the two diagonal shifts to retain at each vertex of \(C_5\) over \(\mathbb F_2\). It checks (5) against forbidden-coordinate reachability and the cyclic-vertex implication for every row. For nonuniform rectangular tests it substitutes a \(q+1\) cycle for one vertex of another \(q+1\) cycle, with unit weights inside and weight \(q+1\) on each remaining vertex. All loads equal the total. It checks (11) on every neighbor subset and tests (8) on the resulting integer lift. Further algebra checks include the weighted determinant inequality on sampled non-coordinate bases, both fork products and the empty-slot exception.

The following are distinct row profiles of the independent sample using (15). They are **not** simultaneous certificates. The replay also checks (8) separately and prints all six seeded irregular orientations.

| \(q=3\) graph | Profiles |
|---|---|
| \(C_4,\ I(7,2),\ I(10,3)\) | respectively four copies of 5, of 10, of 15 |
| \(C_4\) with equal fibers of size 2 | (10,10,10,10) |
| \(C_4\) with fibers \(1,2,4,8\) | (6,10,6,6), (12,20,12,12), (24,25,24,24), (33,20,20,29) |
| Balanced fibers of size 2 with one internal arc | (10,10,10,10), (14,12,12,14) |
| Residual base and extension at 13 | (5,5,5,5) and (17,20,17,17) |
| \(C_{15}(1,2,9)\) and the Cayley graph on \(\mathbb Z_4\times\mathbb Z_3\) with steps \((1,0),(1,1)\) | (16,18,16,16) and (11,13,11,11) |

For strict local tests the root has two private paths of \(r\) vertices, each vertex replaced by \(2r\) twins. Both paths feed the same final group of \(3r\) twins. Every proper neighbor-group cut passes, the full deficit is \(r\), and the anchored and independent profiles are \((40,38,38,40),(108,105,105,108),(224,220,220,224)\) for \(q=3,4,5\), respectively, with zero first-tuple nullity. This graph has sinks. The separate inverse arithmetic control uses \(C_q\), which fails the girth hypothesis. Neither control is a purported global failure.

### Lean 4.35 formalization blueprint

* **Core, symplectic channels.** Formalize (3) by trace annihilators and double orthogonal complement. For (5)–(6) use the existing linear Rado bridge with a common auxiliary summand, then the product-of-minors lemma. The direct implication from containment to exclusion of a cyclic vertex uses only row expansion and the diagonal vertex pivot and can be stated over arbitrary fields.
* **Core, coefficient algebras.** The full-span rigidity theorem (18) is independent of graphs after the two-segment test. A permanent development would separate the weighted determinant inequality for an arbitrary matrix basis, lattice equality and the filtration classification (20). The zero-product countermodel is the boundary of the commutative extension.
* **CH target.** Use signed principal minimality and exact neighborhood weights for (11), then Hall on replicated requests for (8). Keep the \(qA-A_q\) minimality lemma (13) separate from the \(I+qA-J\) theorem. The failure-side generic obstruction in §6 and the fully coupled separation in §4.1 are the relevant impossibility statements. No new conjecture or axiom is needed for any of these conditional reductions.

