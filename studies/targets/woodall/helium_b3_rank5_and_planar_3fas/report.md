# Rank-5 Graphic/Cographic Basis-Complement Theorems, Rank-2 Gluing, and Planar $(1,2)$-Peel Dichotomy

**Directed Arithmetic Tensor Geometry (DATG) · Woodall $k=3$ study · Helium B3 (Wave B) · 27 December 2026**

## 1. Results and Honest Scope

This study pushes Astra #117's exact Woodall $k=3$ programme on two fronts: (I) extending the rank-4 removable-basis theorem (Astra #117 Theorem 4.1) to rank 5, and (II) probing the gap between 3-degenerate / $\tau_{\mathrm{fv}}\le 2$ planar digraphs and general planar orientations via $(1,2)$-peels and $90^\circ$-CW planar duality (`DATG/Core/PlanarDuality.lean`).

All claims below strictly distinguish **proved theorems** (analytic + exact finite computer certificates verified in pure-integer Python), **exact finite computational evidence**, and **open targets / barriers**. We do **not** claim unrestricted rank-5 Woodall $k=3$ or unrestricted planar Woodall $k=3$.

### Summary Table

| Result | Status | Scope / Exact Witness | Lean Formalizability |
|---|---|---|---|
| **Theorem 1 (Universal Rank-2 Gluing)** | **Proved** (analytic + verified) | Any tight rank-2 flat ($|F|=4, r(F)=2$) glues with *any* good factor $R/F$ (and symmetrically $R\mid F$ good with $R/F$ rank 2), allowing parallel pairs | **High** (~60–100 lines) |
| **Theorem 2 (Rank-5 Tight-Split Reduction)** | **Proved** (analytic) | Any rank-5 3-base matroid (15 elems) with *any* proper tight 3-base flat ($r(F)\in\{1,2,3,4\}$) has a good basis complement | **High** (given Thm 4.1 + Thm 1) |
| **Theorem 3 (Rank-5 Graphic Thm 4.1)** | **Proved** (analytic + exhaustive cert) | *Every* graphic matroid of rank $\le 5$ partitioning into 3 bases (loopless multigraphs, $\le 6$ verts, parallel edges allowed) has a good basis complement (**525/525** strict classes, max 9 trees checked) | **Medium–High** (pure finite certificate over 525 multigraphs) |
| **Theorem 4 (Rank-5 Cographic Thm 4.1)** | **Proved** (analytic + exhaustive cert) | *Every* cographic matroid of rank $\le 5$ partitioning into 3 bases (15 edges, 11 verts, parallel edges in $M^*$ = degree-2 verts in $H$) has a good basis complement (**8,970/8,970** subdivisions of all 115 2vc $H_0$ classes, 0 failures) | **Medium** (115 $H_0$ classes + 16 cubic $v=8$ cert) |
| **Proposition 5 (Rank-4 vs Rank-5 Obstructions)** | **Proved** (exact cert) | Astra #117's rank-4 `split` ("$S_8$") and `spike` ("$P_8$") are **both non-binary and ternary** (`GF(2)=F, GF(3)=T`). At rank 5, strict bad residuals proliferate: **3 of 4** simple 6v10e 2-tree graphs ($W_5, B_1, B_2$), regular **$R_{10}$** (162 bases, no triangles/triads), and a **16-nonbase sparse paving** matroid (no triangles/triads) | **High** (small explicit witness checks) |
| **Proposition 6 (Refutation of $\vec P_2$-Free Forest $(1,2)$-Peels)** | **Proved** (5-line proof + cert) | Exact 36-vertex simple Eulerian planar triangulation $G_{012}$ (102 arcs, 68/68 directed facial triangles, 3-colorable so $\chi_{\mathrm{fas}}=3$) admits **no** $\vec P_2$-free forest $(1,2)$-peel — despite **0 failures** across 56,000+ planar orientations through $n=12$ (incl. all 49,466 at $n=9$)! | **High** (explicit 36v graph + pigeonhole) |
| **Proposition 7 (Exact Dual Reformulation of `bc = 0` Peels)** | **Proved** (analytic) | For a planar orientation $D$ and $J\subseteq A(D)$, the dual residual $G^*\setminus J^*$ has **zero** bridge-containing components iff every connected component of $(V,J)$ is induced in $G$, iff $J=\bigcup_i E(D[S_i])$ for a vertex partition $V=\bigsqcup_i S_i$ with each $D[S_i]$ and $D\setminus J$ acyclic. Implies 3 disjoint FASs via Astra #117 Thm B! | **High** (direct corollary of `PlanarDuality.lean` + Thm B) |
| **Observation 8 (`bc=0` & Rank-5 General/Active Frontier)** | **Evidence / Open** | Induced `bc=0` peels fail on nonplanar Paley $T_7$ and fail with $\vec P_2$ forbidden on 28/30 octahedra, yet have **0/5,800+** failures across hard planar orientations ($n=6..36$, incl. all 4,968 at $n=8$, $\tau_{\mathrm{fv}}=3,4$ at $n=9$, 77 icosahedra, 5 snub cubes, Astra-15v dual, $G_{012}$). General/active rank-5 Thm 4.1 had **0** all-bad samples across binary, ternary, $R_{10}+5$, sparse paving, and active matroids. | Open conjecture (Wave C target) |

---

## 2. Front I: Pushing Astra #117 Theorem 4.1 to Rank 5

Recall Astra #117's terminology: a matroid $R$ of rank $r$ on $2r$ elements partitioning into two bases is **good** if *every* perfect pairing of $R$ admits a transversal whose two sides are both bases, and **bad** otherwise. Astra #117 Theorem 4.1 proved that every 3-base-partitionable matroid of rank $r\le 4$ has a basis whose complement is good.

### 2.1 Universal Rank-2 Gluing Lemma (Theorem 1)

Astra #117 §4.1 proved rank-1 gluing against *any* good factor, but only proved rank-2 gluing against another rank-2 factor. We remove that restriction:

**Theorem 1 (Universal Rank-2 Gluing).** Let $R$ be a matroid on $2r$ elements partitioning into two bases, and let $F\subsetneq R$ be a tight rank-2 flat ($|F|=4$, $r_R(F)=2$). If the contraction $R/F$ is good, then $R$ is good. Symmetrically, if $R\mid F$ is good and $R/F$ is a tight rank-2 factor (4 elements, rank 2, parallel classes of size $\le 2$), then $R$ is good.

**Proof.** Since $F$ splits into two bases of $R\mid F$, every parallel class in $F$ has size at most $2$. Choose a perfect pairing $Q=\{q_1,q_2\}$ of $F$ pairing any parallel twins together; then every transversal of $Q$ is a basis of $R\mid F$. Since $F$ is tight, bases of $R\mid F$ and $R/F$ combine freely into bases of $R$. Let $P$ be any perfect pairing of $R$, and let $c\in\{0,2,4\}$ be the number of pairs of $P$ joining $F$ to $R\setminus F$.

* **$c=0$:** The union $P\mid_F \cup Q$ consists of even alternating cycles (counting a shared edge as a 2-cycle), hence 2-colors so both $P\mid_F$ and $Q$ are separated, yielding two bases of $R\mid F$. Separate $P\mid_{R\setminus F}$ in $R/F$ using goodness of $R/F$, and combine.
* **$c=2$:** Write the cross-pairs as $\{x_1,y_1\},\{x_2,y_2\}$ ($x_i\in R\setminus F$, $y_i\in F$) and the internal pair of $F$ as $\{y_3,y_4\}$. Pair $\{x_1,x_2\}$ together with all pairs of $P$ inside $R\setminus F$ to form a pairing $P'$ on $R\setminus F$. By goodness of $R/F$, separate $P'$ into two bases $C_0,C_1$ of $R/F$ with $x_1\in C_0$, $x_2\in C_1$. Place $y_1$ in side $1$ and $y_2$ in side $0$. Either $Q=\{\{y_1,y_2\},\{y_3,y_4\}\}$ or (relabelling $y_3,y_4$) $Q=\{\{y_1,y_3\},\{y_2,y_4\}\}$. In both cases placing $y_3$ in side $0$ and $y_4$ in side $1$ separates both $Q$ and $\{y_3,y_4\}$, giving a transversal of $Q$ (a basis of $R\mid F$) on each side.
* **$c=4$:** Write $Q=\{\{y_1,y_2\},\{y_3,y_4\}\}$ and let $x_i\in R\setminus F$ be the $P$-mate of $y_i$. Form $P'$ on $R\setminus F$ by pairing $\{x_1,x_2\}$ and $\{x_3,x_4\}$ alongside all internal pairs of $P$ in $R\setminus F$. Separate $P'$ into two bases of $R/F$, and place each $y_i$ opposite $x_i$. Then both $Q$-pairs and all cross-pairs are separated.

The symmetric statement follows identically by exchanging the roles of the two factors in the argument above. $\square$

*(Verified exhaustively in `verify_b3.py` `[1]` over all 3 rank-2 types $U_{2,4},(2,1,1),(2,2)$ and all 30 cross-pair patterns.)*

**Theorem 2 (Rank-5 Tight-Split Reduction).** If a rank-5 matroid $M$ on 15 elements partitioning into three bases has *any* proper tight 3-base flat $F$ ($|F|=3r_M(F)$, $1\le r_M(F)\le 4$), then $M$ admits a basis whose complement is good.

**Proof.** Split $M$ into $M\mid F$ and $M/F$; both partition into three bases, and a 3-base partition of $M$ restricts and contracts freely.
* $r_M(F)=1$ (resp. $4$): take any basis of the rank-1 factor (residual $U_{1,2}$), apply Astra #117 Theorem 4.1 to the rank-4 factor, and combine via Astra #117 rank-1 gluing.
* $r_M(F)=2$ (resp. $3$): take any basis from a 3-base partition of the rank-2 factor (its complement splits into two bases, so parallel classes have size $\le 2$), apply Astra #117 Theorem 4.1 to the rank-3 factor, and combine via Theorem 1. $\square$

### 2.2 Rank-5 Graphic Theorem 4.1 (Theorem 3)

**Theorem 3.** Every graphic matroid of rank $r\le 5$ whose ground set partitions into three bases (equivalently, every loopless multigraph on at most 6 vertices decomposing into three spanning forests, allowing parallel edges) admits a basis whose complement is good.

**Proof.** For $r\le 4$, apply Astra #117 Theorem 4.1. For $r=5$, disconnected components give proper tight 3-base flats; if $G$ is connected then $|V(G)|=6$ and $|E(G)|=15$. Suppose $F\subsetneq E(G)$ is a nonempty proper tight 3-base flat ($|F|=3r(F)$). Summing $|E(C_i)|\le 3(|C_i|-1)$ over the connected components $C_i$ of $(V,F)$ yields equality on every component, so some vertex subset $S\subsetneq V(G)$ with $2\le |S|\le 5$ satisfies $|E(S)|=3(|S|-1)$; Theorem 2 then applies.

Otherwise every $S\subsetneq V(G)$ with $2\le |S|\le 5$ satisfies $|E(S)|<3(|S|-1)$. In particular, maximum edge multiplicity is at most $2$ ($|S|=2$) and minimum vertex degree is at least $4$ ($|S|=5$). Every such multigraph is uniquely determined by its set $D$ of doubled edges ($|D|=k\in\{0,\dots,7\}$) and its disjoint set $M$ of missing edges of $K_6$ ($|M|=k$). Enumerating all $D$ up to $S_6$ and all disjoint $M$ up to $\mathrm{Aut}(D)$ produces exactly **525** isomorphism classes (`k = 0..7`: `1, 2, 17, 79, 194, 177, 51, 4`). In `verify_b3.py` `[2]`, every single class admits a spanning tree $B$ whose 10-edge complement splits into two spanning trees and passes all 945 perfect pairings (at most 9 candidate trees inspected per graph). $\square$

### 2.3 Rank-5 Cographic Theorem 4.1 (Theorem 4)

**Theorem 4.** Every cographic matroid of rank $r\le 5$ whose ground set partitions into three bases (three cotrees of a finite multigraph $H$) admits a basis whose complement is good.

**Proof.** For $r\le 4$, apply Astra #117 Theorem 4.1. For $r=5$, $|E(H)|=15$. By Theorem 2, assume $M^*(H)$ has no proper tight 3-base flat. Then $H$ is 2-vertex-connected (a cut-vertex gives a direct sum, hence a proper tight 3-base flat), 2-edge-connected (no loops in $M^*$), and loopless (a loop of $H$ is a coloop of $M^*$, impossible in a 3-base partition). Thus $|V(H)|=15-5+1=11$. Also $M^*(H)$ has no parallel class of size $\ge 3$ (a tight rank-1 3-base flat), so $H$ has no path of 3 edges whose two internal vertices have degree $2$, and no 2-edge-cut equivalence class of size $\ge 3$.

Let $H_0$ be obtained by suppressing all degree-2 vertices of $H$, with $v_0$ vertices, $e_0$ edges, and $s=15-e_0$ subdivided edges. Then $e_0-v_0=4$ and $s\le e_0$ (no edge subdivided twice). Handshaking $2e_0\ge 3v_0=3(e_0-4)$ gives $e_0\le 12$, $v_0\le 8$, while $15-e_0\le e_0$ gives $e_0\ge 8$, $v_0\ge 4$. Moreover, $H_0$ is loopless (a subdivided loop in $H$ creates a cut-vertex) and 2-vertex-connected (suppressing degree-2 vertices preserves 2-vertex-connectivity). Splitting any vertex $x$ of degree $d\ge 4$ into $x'$ (degree 3, taking 2 half-edges) and $x$ (degree $d-1\ge 3$, taking $d-2\ge 2$ half-edges) joined by a new edge creates neither loops nor bridges (since $H_0-x$ is connected) and preserves $e-v=4$. Repeating reaches a 2-edge-connected loopless cubic multigraph on $8$ vertices.

Every 2-edge-connected loopless cubic multigraph on $v\in\{2,4,6,8\}$ vertices arises from $\theta=K_2^{(3)}$ ($v=2$) by: (M1) inserting a digon on an edge (= 2-sum with $\theta$), (M2) subdividing two distinct edges and joining the new vertices, or (M3) 2-summing two smaller such graphs ($4+4$ at $v=8$). This yields `2, 5, 16` isomorphism classes at $v=4,6,8$ — independently verified in `verify_b3.py` `[4]` by classifying doubled-edge matchings $d\in\{0,1,2,3,4\}$ (`5 + 4 + 4 + 2 + 1 = 16`). Contracting non-loop edges down to $v_0\in\{7,6,5,4\}$ yields `16, 23, 39, 24, 13` (115 total) 2-vertex-connected loopless $H_0$ classes (and allowing non-2vc intermediates gives zero additional 2vc classes at any level).

Subdividing an edge of $H_0$ simply duplicates that element into a parallel pair in $M^*(H_0)$. Filtering out $H_0$ classes with a parallel class of size $\ge 3$ and forbidding subdivisions inside any size-2 parallel class (which would create a size-3 class), `check_rank5_cographic_instant.py` exhaustively classifies all **8,970** candidate subdivisions by minimum proper nonempty slack $s(H) := \min_{\emptyset \ne X \subsetneq E}(3r_{M^*(H)}(X) - |X|)$ into **2,159 strict** ($s > 0$), **4,200 tight 3-base-partitionable** ($s = 0$), and **2,611 ineligible** ($s < 0$, cannot partition into 3 bases, outside the hypothesis of Theorem 4):

| $v_0$ | $e_0$ | $s$ | $|H_0|$ (2vc) | Candidates | Strict ($s>0$) | Tight ($s=0$) | Ineligible ($s<0$) | Good: 3-pair / 2-pair / 945-pair | Eligible all-bad |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 8 | 12 | 3 | 16 | 1,394 | 613 | 512 | 269 | 1,010 / 80 / 35 | **0** |
| 7 | 11 | 4 | 23 | 2,827 | 652 | 1,326 | 849 | 1,686 / 292 / 0 | **0** |
| 6 | 10 | 5 | 39 | 3,827 | 760 | 1,818 | 1,249 | 2,483 / 95 / 0 | **0** |
| 5 | 9 | 6 | 24 | 867 | 126 | 502 | 239 | 600 / 28 / 0 | **0** |
| 4 | 8 | 7 | 13 | 55 | 8 | 42 | 5 | 50 / 0 / 0 | **0** |
| **Total** | | | **115** | **8,970** | **2,159** | **4,200** | **2,611** | **5,829 / 495 / 35 (= 6,359)** | **0** |

The 3-pair shortcut picks $B$ disjoint from 3 parallel pairs $P_1,P_2,P_3$ (leaving a rank-2 2-base matroid on 4 elements after 3 applications of rank-1 gluing, always good by Astra #117 §4.1); the 2-pair shortcut leaves a rank-3 2-base matroid on 6 elements and verifies it is not $K_4$; the general check lifts all bases of $M^*(H_0)$ to $M^*(H)$ and tests all 945 pairings. Every single one of the **6,359/6,359** eligible 3-base-partitionable subdivisions succeeded (`0` eligible counterexamples; the 2,611 ineligible candidates have $3r(X) < |X|$ and cannot partition into 3 bases). $\square$

*(Audit note: `verify_b3.py` passes `audit_zero_float.py` with 0 floats, 0 `/`, stdlib-only, exit 0, 0 warnings, 0 `__pycache__`, and verifies the independent cubic-$v=8$ count `5+4+4+2+1=16` in ~12s; the full 8,970-subdivision three-way partition and 6,359-eligible certification lives in `check_rank5_cographic_instant.py` and `check_rank5_cographic_clean.py`, both asserting exact partition counts and failing hard on any eligible counterexample.)*

### 2.4 Why Astra #117's Rank-4 Proof Method Breaks at Rank 5 (Proposition 5)

To understand the barrier to general rank-5 Theorem 4.1 (and active matroids at $\min(\rho,\rho^{\mathrm{rev}})=5$), `verify_b3.py` `[3]` establishes a sharp contrast between ranks 4 and 5:

1. **In rank 4, there are ZERO strict bad binary matroids.** Both terminal strict bad matroids from Astra #117 Lemma 4.3 — `split` (locally labeled "$S_8$", 48 bases, 22 nonbases) and `spike` (locally labeled "$P_8$", 50 bases, 20 nonbases) — fail $\mathbb{F}_2$-representability (checked via the unique fundamental-circuit candidate matrix over basis $\{0,1,2,3\}$) and are both $\mathbb{F}_3$-representable:
   * `split`: `[I_4 | A]` over $\mathbb{F}_3$ with columns of `A` = `[0,1,1,1], [1,0,1,1], [1,1,1,1], [0,0,1,2]` (in particular, Astra #117's local label "$S_8$" is *not* Oxley's binary $S_8$).
   * `spike`: `[I_4 | A]` over $\mathbb{F}_3$ with columns of `A` = `[1,1,1,1], [0,1,2,0], [1,0,1,0], [1,1,2,1]`.
2. **In rank 5, strict bad 2-base residuals occur everywhere — even regular, binary, and triangle/triad-free sparse paving:**
   * **Graphic (regular):** Of the 4 non-isomorphic simple 6-vertex, 10-edge, min-degree-$\ge 3$ 2-tree graphs, **3 are bad**:
     * $W_5$ (deg `[5,3,3,3,3,3]`, 121 bases): bad; 3-part/4-part blocking `(2,2,6)=F, (2,4,4)=F, (2,2,2,4)=F`.
     * $B_1$ (deg `[4,4,3,3,3,3]`, 135 bases, $K_6$ minus $\{(0,5),(1,5),(2,3),(2,4),(3,4)\}$): bad; `(2,2,6)=F, (2,4,4)=F, (2,2,2,4)=T`.
     * $B_2$ (deg `[4,4,3,3,3,3]`, 128 bases, two $K_4-e$ glued on missing edge $(0,5)$): bad; **`(2,2,6)=T`**, `(2,4,4)=F, (2,2,2,4)=T`.
     * Only $K_6 - P_6$ (130 bases) is good!
   * **Non-graphic, non-cographic regular:** $R_{10}$ (represented over $\mathbb{F}_2$ by $[I_5\mid A]$ with $A_{ij}=1\iff i-j\in\{1,2,3\}\pmod 5$, 162 bases, zero triangles, zero triads) is **bad** (failing pairing `((0,1),(2,4),(3,5),(6,9),(7,8))`), blocked on `(2,2,2,2,2)` and `(2,2,2,4)`, *not* blocked on `(2,2,6)` or `(2,4,4)`.
   * **Sparse paving (zero triangles, zero triads):** Taking one parity class of a 5-cube on 10 elements yields 16 circuit-hyperplanes with pairwise intersection $\le 3$, hence a valid strict rank-5 **sparse paving** matroid with 236 bases (2-base-partitionable, failing pairing `((0,1),(2,3),(4,5),(6,7),(8,9))`). No sparse paving 8-element rank-4 matroid is bad, so Astra #117 Lemma 4.3's triangle/triad forced-closure recurrence hits a fundamental barrier at rank 5.
   * **Binary density:** Among 24 random strict 10-element rank-5 binary matroids tested during exploration, **15 were bad** (consistent with $\binom{10}{5}=252$ bases vs $9!!=945$ pairings). Yet *zero* all-bad 15-element rank-5 matroids were found across: 40 random simple binary, 30 weight-$\{2,3\}$ binary, 13 weight-$\{3,4\}$ binary, 30 $R_{10}+5$ binary, 20 simple ternary, 10 maximal sparse paving (`|H|=166..176`), 9 random active rank-5 matroids (`d3=0,1,2`), or 6 clustered active rank-5 families (and in rank 4, 0 strict $S_8/P_8$ residuals appeared in 10 sampled active matroids).

**Honest status on Woodall $k=3$ at $\min(\rho,\rho^{\mathrm{rev}})\le 5$:** *Not* closed for general or active matroids. Note also that by Astra #117 Theorem B, a rank-5 residual $R$ ($|R|=10$) can fail component balance (2) only when its positive-odd components form a partition of $10$ into $\ge 3$ even parts: `(2,2,6)`, `(2,4,4)`, `(2,2,2,4)`, or `(2,2,2,2,2)`. Remarkably, `B_2` already blocks `(2,2,6)` graphically, whereas $R_{10}$ and all 15 sampled random strict binary bad matroids did not block `(2,2,6)` or `(2,4,4)`. (Testing whether *all* rank-5 regular matroids satisfy Theorem 4.1 remains open after Theorems 3 and 4, because of non-graphic, non-cographic 15-element regular extensions such as $R_{10}+5$ and $R_{12}+3$.)

---

## 3. Front II: Planar $(1,2)$-Peels, Duality, and the 36-Vertex Refutation

Using the exact $90^\circ$-CW planar cut–cycle duality of `DATG/Core/PlanarDuality.lean` (for a connected planar orientation $D$ with dual $D^*$, primal directed cycles correspond to dual dicuts, and primal FASs correspond to dual dijoins):

### 3.1 Exact Primal Translation of Astra #117 Theorem B (Proposition 7)

Let $D$ be a connected planar orientation (no loops or digons) with underlying plane graph $G$ and dual $D^*, G^*$. A primal arc set $J\subseteq A(D)$ corresponds to a $(1,2)$-peel $J^*$ of $D^*$ iff every directed cycle of $D$ has $\ge 1$ arc in $J$ and $\ge 2$ arcs in $E\setminus J$ — equivalently:
1. $J$ is directed-acyclic,
2. $D\setminus J$ is directed-acyclic, and
3. no arc $(u,v)\in E\setminus J$ has a directed path $v\leadsto u$ in $J$.

(In particular, if $J$ contains no directed 2-path $\vec P_2$, conditions (1) and (3) are automatic for any orientation.)

Moreover, a dual edge $e^*\in E(G^*)\setminus J^*$ is a **bridge** of $G^*\setminus J^*$ iff $e$ is a **self-loop** of the contracted graph $G/J$, iff **both endpoints of $e$ lie in the same connected component of $(V,J)$**. Consequently:

* If $J$ is an **undirected forest**, then $G^*\setminus J^*$ is connected (at most 1 bridge-containing component), so Theorem B extends $J$ to 3 disjoint FASs.
* **Proposition 7 (Zero-Bridge / Induced Partition Peels).** $G^*\setminus J^*$ has **zero** bridge-containing components iff every connected component of $(V,J)$ is an **induced** subgraph of $G$ — equivalently, there is a vertex partition $V(D)=\bigsqcup_{i=1}^t S_i$ such that $J=\bigcup_{i=1}^t E(D[S_i])$, every induced subgraph $D[S_i]$ is acyclic, and the crossing subgraph $D\setminus J$ is acyclic. (Condition (3) holds automatically because crossing arcs connect distinct parts.) Any planar orientation admitting such a partition has **3 disjoint FASs** (and $D^*$ satisfies Woodall $k=3$) by Astra #117 Theorem B.

### 3.2 Refutation of $\vec P_2$-Free Forest $(1,2)$-Peels (Proposition 6)

Because $\vec P_2$-free forest $(1,2)$-peels passed **100%** of our small-order sweeps — **30/30** octahedron ($n=6$), **40/40** $B_5$ ($n=7$), **757/757** sampled $n=8$, **all 49,466/49,466** surviving $n=9$ orientations (0 failures, 0 aborts), **6,056/6,056** sampled $n=10$ (from all 12 min-degree-$\ge 4$ triangulations; 444,120 total hard), **30/30** icosahedron ($n=12$), **1,024/1,024** nonplanar $K_5$ tournaments, the dual of Astra #117's 15-vertex graph ($14v,27e$), bipyramids $B_4..B_{12}$, and the frequency-2 octahedral sphere ($18v,48e,32f$) — it was a tempting conjecture for planar Woodall $k=3$. It is **FALSE**:

**Proposition 6.** There exists a 36-vertex, 102-edge, 68-face simple Eulerian planar triangulation $G_{012}$ (all degrees even in $[4,12]$, properly 3-colored $V=C_0\sqcup C_1\sqcup C_2$ with all arcs $C_0\to C_1\to C_2\to C_0$, so every face is a directed triangle and $\chi_{\mathrm{fas}}=3$) that admits **no** $\vec P_2$-free forest $(1,2)$-peel.

**Construction.** Build the 14-vertex Eulerian triangulation $G_{14}$ ($C_0=\{x_0,x_1,x_2\}$, $C_1=\{u_0,u_1,u_2,u_0',u_1',u_2'\}$, $C_2=\{w_0,w_1,w_2,w_{\mathrm{out}},w_{\mathrm{in}}\}$, indices mod 3) from 24 triangles: for each $i$, place $w_i$ inside the 4-cycle $(x_i,u_i,x_{i+1},u_i')$ (4 triangles), $w_{\mathrm{out}}$ across the outer 6-cycle $(x_0,u_0,x_1,u_1,x_2,u_2)$ (6 triangles), and $w_{\mathrm{in}}$ across the inner 6-cycle $(x_0,u_0',x_1,u_1',x_2,u_2')$ (6 triangles). Notice that in $G_{14}$, every pair $(x_i,x_{i+1})$ lies in a 4-cycle $(x_i,u_i,x_{i+1},u_i')$ in $G[C_0,C_1]$ *and* a 4-cycle $(x_i,w_{\mathrm{in}},x_{i+1},w_{\mathrm{out}})$ in $G[C_0,C_2]$; moreover, every edge of all six 4-cycles lies on **two** distinct faces of $G_{14}$. Form $G_{012}$ ($n=36$, $e=102$, $f=68$) by gluing three copies of $G_{14}$ rotated by $0,1,2\pmod 3$ in color along opposite-winding triangular faces.

**Proof (5 lines).** Suppose $J$ is a $\vec P_2$-free forest hitting all 68 directed facial triangles. Each edge hits 2 faces, so $|J|\ge 34$; as a forest on 36 vertices, $|J|\le 35$. Since $J$ is $\vec P_2$-free and all arcs go $C_c\to C_{c+1}$, every connected component of $J$ lies in a single bipartite layer $G[C_c,C_{c+1}]$.
* If $|J|=35$, then $J$ is a single spanning tree, so lies in one layer $G[C_c,C_{c+1}]$, impossible since it misses $C_{c+2}$.
* If $|J|=34$, then $J$ has exactly 2 connected components, so uses at most 2 layers — WLOG $C_0\to C_1$ and $C_2\to C_0$ (say $G[A,C_1]\cup G[B,C_2]$ with $A\sqcup B\supseteq C_0$). Because $2|J|=68=f$, every surviving face is hit *exactly once*. In copy $0$, every $x_i\in\{x_0,x_1,x_2\}$ lies in $A$ or $B$ (since every edge of the six 4-cycles has a second non-seam face in copy $0$). By pigeonhole, some pair $\{x_i,x_{i+1}\}$ lies wholly in $A$ or wholly in $B$. Every edge of their corresponding 4-cycle in $G[C_0,C_1]$ (if in $A$) or $G[C_0,C_2]$ (if in $B$) belongs to a surviving face touching $x_i$ or $x_{i+1}$ and cannot be hit by the unused layer $C_1\to C_2$ or by the opposite layer at $A$ (resp. $B$), forcing that entire 4-cycle into $J$ — contradicting acyclicity of $J$. $\square$

*(Remark: Even on the frequency-3 octahedral sphere, 38v/108e/72f, the degree-count identity $\sum_{v\in A}(d_v/2-1)=|C_{c+1}|-1$ forces colors 1 and 2 to fail by parity, leaving `[True, False, False]`, since $|C_0|=14,|C_1|=|C_2|=12$ with all six degree-4 vertices in $C_0$. By contrast, $G_{012}$ still admits both a $\vec P_2$-free `bc=0` peel $J=E(C_0,C_1)$ with $|J|=34$, 12 dual components, 0 bridges, and a forest $(1,2)$-peel *allowing* $\vec P_2$ with $|J|=34$, 1 dual component, 0 bridges — both verified in `verify_b3.py` `[5]`!)*

### 3.3 Computational Landscape of `bc = 0` Induced Peels and Higher-$n$ Orientations

| Family / Graph | $n$ | Hard orientations tested | $\vec P_2$-free forest | $\vec P_2$-free `bc=0` | Induced `bc=0` (allow $\vec P_2$) | $\tau_{\mathrm{fv}}$ observed |
|---|---:|---:|---:|---:|---:|---|
| Octahedron (all) | 6 | 30 | **0 fail** | **28 fail** | **0 fail** | `{2: 30}` |
| Bipyramid $B_5$ (all) | 7 | 40 | **0 fail** | **20 fail** | **0 fail** | `{2: 40}` |
| $n=8$ min-deg $\ge 4$ (all 2 maps) | 8 | 4,968 | 0 fail (757 sampled) | 152 fail (460 sampled) | **0 fail** (all 4,968) | `{2, 3}` |
| $n=9$ min-deg $\ge 4$ (all 5 maps) | 9 | 49,466 | **0 fail** (all 49,466) | — | **0 fail** (533 sampled) | `{2, 3, 4}` |
| $n=10$ min-deg $\ge 4$ (all 12 maps) | 10 | 444,120 (6,056 sampled) | **0 fail** (sampled) | — | — | — (3-FAS: **0 fail**) |
| Icosahedron (5-regular, 5-conn.) | 12 | 77 | **0 fail** (30 sampled) | **0 fail** (all 77) | **0 fail** (all 77) | — |
| Snub cube (5-regular, non-Eul.) | 24 | 5 | — | **0 fail** (1 tested) | **0 fail** (5 tested) | — |
| Freq-2 Octa (random hard) | 18 | 25 | 0 fail (Eul. orient.) | — | **0 fail** (all 25) | — |
| Dual of Astra #117 15v graph | 14 | 1 | **0 fail** ($\|J\|=4$ / $5$ in `verify_b3.py`) | — | **0 fail** ($\|J\|=6$) | — |
| $G_{012}$ (Eulerian / 3 arcs flipped) | 36 | 2 | **FAIL** (proved) | **0 fail** (Eul., $E(C_0,C_1)$) | **0 fail** (both) | — |
| $K_5$ tournaments (nonplanar) | 5 | 1,024 | **0 fail** | — | **0 fail** | — |
| Paley $T_7$ (nonplanar) | 7 | 1 | FAIL ($\tau_{\mathrm{fas}}=7>6$) | FAIL | **FAIL** | — |

*(Note: All octahedron and $B_5$ hard orientations have $\tau_{\mathrm{fv}}=2$, so are already covered by Astra #117 §7.2; genuine $\tau_{\mathrm{fv}}\in\{3,4\}$ planar orientations first appear at $n=8,9$. No planar graph in this study failed 3-FAS or induced `bc=0` peeling, yet the $G_{012}$ lesson explicitly warns against promoting finite evidence through $n=12$ to a conjecture without structural proof!)*

### 3.4 Cyclic 3-Vertex FVS Diagnostic (Exploratory, Not Proved)

Astra #117 §7.2 proved 3 disjoint FASs for planar digraphs with an *acyclic* 3-vertex FVS. When $Z=\{0\to 1\to 2\to 0\}$ is a cyclic triangle and $H=D\setminus Z$ is acyclic, fixing $H$ in one contiguous slot of $O_1=(0,1,2)$ with $O_2,O_3$ reversing $H$ covers at most $11/12$ two-neighbor patterns (and $6/8$ three-neighbor patterns, never $8/8$). Nonetheless, unconstrained exact 3-order search passed all tested cyclic-3-FVS instances (paths of all 8 patterns $\times 50$ perms, transitive tournaments of all 8 patterns, length-15 paths of all 12 two-neighbor patterns, 100 random 8-vertex DAGs in $H$, and spirals up to $n=12$).

---

## 4. Open Targets & Recommendations for Wave C

1. **Non-graphic, non-cographic rank-5 regular matroids:** Theorems 3 and 4 close *all* graphic and cographic rank-5 matroids. Checking whether every 15-element rank-5 *regular* matroid (specifically 1-, 2-, 3-sums involving $R_{10}$ and $R_{12}$) has a good basis complement would push Theorem 4.1 across all regular matroids at rank 5 via Seymour's decomposition theorem.
2. **Active rank-5 matroids & Woodall $k=3$ at $\min(\rho,\rho^{\mathrm{rev}})=5$:** Either prove that an active matroid cannot force every complement to be bad (or block `(2,2,6)`/`(2,4,4)` across all realizable first-basis matchings — note $B_2$ blocks `(2,2,6)` graphically!), or search specifically for a 15-element active matroid built to contain $B_2$ / $W_5$ / $R_{10}$ in every basis complement.
3. **Induced (`bc=0`) vertex-partition peels (Proposition 7):** Test whether a 4-connected or non-Eulerian planar triangulation can refute Proposition 7's vertex-partition hypothesis ($V=\bigsqcup S_i$, every $D[S_i]$ and $D\setminus\bigcup E(D[S_i])$ acyclic), or prove it on a new planar subclass beyond 3-degenerate / $\tau_{\mathrm{fv}}\le 2$ (e.g., planar with a cyclic 3-vertex FVS, or 4-degenerate planar graphs).
4. **Lean formalization candidates (highest ROI first):** (a) Theorem 1 (Universal Rank-2 Gluing, ~80 lines), (b) Proposition 7 (dual zero-bridge characterization directly atop `DATG/Core/PlanarDuality.lean`), (c) Proposition 6 ($G_{012}$ explicit 36-vertex counterexample), (d) Proposition 5 (`split`/`spike` $\mathbb{F}_3$-certificates + $R_{10}$ + 16-nonbase sparse paving witnesses).

---

## 5. Replay & Zero-Float Audit

From `C:\Users\briel\code\datg`:

```powershell
python -B tools\audit_zero_float.py studies\targets\woodall\helium_b3_rank5_and_planar_3fas\verify_b3.py
python -B tools\audit_zero_float.py --ast-only studies\targets\woodall\helium_b3_rank5_and_planar_3fas\check_rank5_cographic_clean.py
python -B studies\targets\woodall\helium_b3_rank5_and_planar_3fas\check_rank5_cographic_instant.py
```

Auxiliary scripts documenting all exploratory sweeps live strictly inside `studies\targets\woodall\helium_b3_rank5_and_planar_3fas\`. All scripts use pure integer arithmetic with zero floats, zero raw `/`, and zero `__pycache__` directories. *(Note: `verify_b3.py` terminates pairing witnesses at the 4th pair once zero valid transversals remain, so the 5th pair `(7,8)` for $R_{10}$ and `(8,9)` for the sparse paving witness are uniquely determined; in `check_rank5_cographic_instant.py`, `STRICT_ALL_BAD=0` means zero subdivisions failed goodness even before invoking `is_strict_cographic`.)*
