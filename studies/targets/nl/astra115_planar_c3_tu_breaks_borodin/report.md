# DATG #115 · Triangle transversals and fractional acyclic covers

Directed Arithmetic Tensor Geometry · Neumann–Lara × Tuza  
[Exact verifier](verify_astra115.py) · Research proofs and finite certificates, no new Lean claims

## Results and scope

**GENUINELY OPEN in this study.** I do not prove a uniform gap below $5/2$ for all planar orientations. I also do not resolve the unrestricted directed-triangle $3/2$ conjecture. The distinction between an improvement for each finite graph and one for the supremum matters here.

| Status | Hypothesis | Conclusion |
|---|---|---|
| **PROVED** | Every planar orientation of finite order $n\ge1$ | $1/\vec\chi_f\ge 2/5+1/(10(2^n-1))$ in §5.1. The gain vanishes as $n$ grows. |
| **PROVED** | Planar, at most two arc-disjoint directed triangles | $\vec\chi_f\le 7/3$ |
| **PROVED** | Planar, at most three arc-disjoint directed triangles | $\vec\chi_f\le119/48$ |
| **PROVED** | Planar, all directed triangles hit by two vertices | $\vec\chi_f\le29/12$ |
| **PROVED** | A directed triangle whose deletion leaves a partial 2-tree | $\vec\chi_f\le39/16$ without planarity, $\le7/3$ with planarity |
| **PROVED** | Planar, any three vertices whose deletion leaves a partial 2-tree | $\vec\chi_f\le39/16$ |
| **PROVED** | Any orientation of a partial 4-tree | A $(7,3)$-dicoloring, hence $\vec\chi_f\le7/3$ |
| **PROVED** | Planar, $\Delta^+\le3$ or $\Delta^-\le3$ | $\vec\chi_f\le2717/1087$ via a weighted stability inequality |
| **PROVED** | Planar with maximum average degree at most five | $\vec\chi_f\le42/17$ |
| **PROVED** | Planar with a proper four-coloring having no bichromatic directed square | $\vec\chi_f\le12/5$, including 5-connected planar triangulations |
| **PROVED** | Every directed triangle has a private arc | Sharp $\tau(c,d)\le(3/2)\nu(c,d)$ for integer arc costs and triangle demands |
| **REFUTED / SEPARATED** | Fractional vertex hits versus random integral hits | The former have optimal maximum coordinate $1/3$ when triangles exist. The planar supremum for the latter is $1/2$. |
| **REFUTED / SEPARATED** | Arc TU alone, or the exact ratio $3/2$, without planarity | Either can coexist with arbitrarily large $\vec\chi_f$, even when every arc belongs to a directed triangle. |

All graphs are finite, simple and oriented. For $D$ nonempty, let $w$ be any nonnegative vertex weighting with $w(V)=1$ and put
$$
 a=a_w(D)=\max_{D[A]\ \mathrm{acyclic}}w(A).
$$
Finite LP duality gives $1/\vec\chi_f(D)=\min_w a_w(D)$. A distribution on induced DAGs with every marginal at least $p>0$ gives a cover of cost $1/p$. All statements about weights below allow zero weights.

Use $\mathcal T$ for the directed triangles, $M$ for their arc incidence matrix and $\tau,\nu$ for the minimum arc cover and maximum arc-disjoint packing. With integer costs $c$ and demands $d$, minimize $c^Tx$ over $Mx\ge d$ or maximize $d^Ty$ over $M^Ty\le c$, with nonnegative integer vectors. Without arguments both data vectors are all ones.

The repository inputs are [Tuza.lean](../../../../DATG/Targets/Tuza.lean), [Neon #11, §§2–3](../../tuza/neon11_neumann_lara_and_tuza_strike1/report.md) and [Neon #19, §1.2](../../../core/neon19_jugular_closure_nl_es_ch/report.md). The Lean theorem `planar_oriented_c3_totally_unimodular` takes a `PlanarTriangleSystem` supplying the nesting hypotheses. The geometric instantiation is the argument of Neon #11, §3.2. The separate Lean minimax theorem is `PlanarTriangleSystem.weighted_minimax`. Neither statement substitutes vertex columns for arc columns.

## 1. What the two transversal relaxations give

### 1.1 · REFUTED / SEPARATED — vertex rounding from arc TU

If $\mathcal T\ne\varnothing$, minimizing $\|y\|_\infty$ subject to $\sum_{v\in T}y_v\ge1$ and $0\le y\le1$ gives exactly $1/3$ by a single row and the constant vector. For no triangles it gives zero. For a random integral transversal $X$, the minimum possible $\max_v\Pr(v\in X)$ is instead
$$
 p_{\rm int}=1-\frac1{\chi_f(\mathcal T)},
$$
where the independent sets of the vertex hypergraph $\mathcal T$ are the vertex subsets inducing no directed triangle. This follows by complementing each draw and normalizing the fractional cover of that hypergraph.

Take the planar $K_4$ on $a,b,x,y$ with arcs $a\to b$, $b\to x,y$, $x,y\to a$, $x\to y$, and add $y\to z\to x$ along the edge $xy$. The triangles are $abx,aby,xyz$. Their vertex matrix on $a,x,y$ has determinant of absolute value two. Every transversal has size at least two. The five equiprobable pairs
$$
 xy,\ az,\ bz,\ ax,\ by
$$
are transversals with all marginals $2/5$. The arc matrix is TU. This instance also has acyclic hits in every draw.

In fact $\sup_{\rm planar}p_{\rm int}=1/2$. A uniformly random pair of classes in a proper four-coloring hits every triangle and gives marginal $1/2$. For the reverse bound use the planar 3-tree family of Neon #11, Theorem 2.3(2). In any oriented chordal graph a shortest directed cycle must be a triangle, since either direction of a chord shortens it. Thus on that family $\chi_f(\mathcal T)=\vec\chi_f(D)\ge(2k+3)/(k+2)$, giving $p_{\rm int}\ge(k+1)/(2k+3)$.

### 1.2 · PROVED — the exact accounting and an arc decomposition

The [Li–Mohar theorem, Theorem 1.2](https://arxiv.org/pdf/1606.06114) gives two DAG colors for a planar orientation if a single vertex hits all directed triangles, including the triangle-free case. If we retain only the two colors of $D-X$, the marginal guaranteed by selecting one uniformly is $(1-p_v)/2$ at $v$, where $p_v=\Pr(v\in X)$. The resulting certificate $2/(1-\max p_v)$ cannot beat $5/2$ on a graph with a triangle. If $X$ is itself a DAG, assigning the same weight $s$ to each residual class and weight $t$ to $X$ costs $2s+t$ and covers $v$ to $s(1-p_v)+tp_v$. On a directed triangle with a uniform singleton hit this expression is $(2s+t)/3$. This rules out the suggested cost formula for these three columns. Absorption or a different family of columns is essential.

Planar arc TU gives an exact partition of **all arcs** into three sets, each meeting every directed triangle exactly once. In the box $[0,1]^A$ the system $Mx=\mathbf{1}$ has the constant $1/3$ solution and an integral vertex by TU. Remove its support. The remaining matrix has row sums two, so repeat with $1/2$, then take the remaining arcs. The same induction works for constant row sum $k$ in any zero-one TU matrix. This distinction explains why the next argument pays for endpoints selectively and leaves one book of triangles untouched.

## 2. From a small arc packing to a large weighted DAG

### PROVED — weighted packing after reserving a vertex

For each vertex $z$ put $c(uv)=\min(w(u),w(v))$ on the arcs of $D-z$ and let $P_z(w)$ be the maximum total mass of a fractional directed-triangle packing there with these capacities. Then
$$
 a_w(D)\ge\frac{1-\min_z P_z(w)}2 .
$$
Indeed the arc cover polytope with unit demands can be intersected with the unit box without increasing the minimum. By TU it has an integral optimum even for real costs. LP duality gives cost $P_z(w)$. Take a cheaper endpoint of each selected arc, counting repeated vertices just once. Deleting them costs at most $P_z(w)$ and leaves all surviving triangles through $z$. Apply Li–Mohar and keep a heavier class. In particular a near-extremal weight with $a=2/5+\epsilon$ must support a packing of mass at least $1/5-2\epsilon$ **after deleting any one vertex**. On $k$ disjoint directed triangles with uniform weights, $P_z=(k-1)/(3k)$, so the inequality alone loses its improvement already at $k=3$.

One can also apply any uniform bound separately on the underlying graph's blocks, allowing a different argument on each block. For a common marginal $p$, thin each block's DAG law independently at each vertex until each marginal equals $p$. At a cut vertex, couple the two laws by first drawing its common inclusion bit and then sampling each side conditionally. The union is acyclic since every simple cycle lies in one block. Induction along the block tree proves the same bound globally. Thus the following packing hypotheses can be imposed per block, allowing unbounded total packing.

### 2.1 · PROVED — two arcs or two vertices

A book means the triangles containing one fixed arc. By planar minimax, $\nu\le k$ gives a cover by at most $k$ arcs. First take $k=2$. A single book is handled directly by Li–Mohar. If two cover arcs meet, a single vertex hits all triangles. Otherwise deleting **any** of their four endpoints leaves at most one book. By Li–Mohar, every endpoint therefore has weight at least $s=1-2a$. Among any four vertices three induce a DAG. Indeed, complete to a tournament and take a vertex with two out-neighbors and those neighbors. Hence $a\ge3s$, or $a\ge3/7$. This proves the $7/3$ claim, including the simpler zero- and one-book cases.

For the separate two-vertex statement let $x,y$ hit all triangles, $m=w(x)+w(y)$. Deleting either leaves a single hitting vertex, so $m\ge2-4a$. Order the two vertices as $x,y$ following their arc if present. If adjacent, let $B$ consist of the vertices with $y\to v\to x$. Otherwise let $B=\varnothing$ and allow either order as explained below. Write $b=w(B)$.

For adjacent endpoints the common neighborhood induces a forest. A cycle there contracted to a triangle, together with the two adjacent endpoints, would give a $K_5$ minor. Thus $B$ together with the heavier endpoint is acyclic and $a\ge b+m/2$. Every vertex outside $B\cup\{x,y\}$ fits at least one of the three positions before, between or after the endpoints. Fix one such position for each vertex. A heaviest position contains a DAG of at least half its weight since $D-\{x,y\}$ is directed-triangle-free. It can be inserted as one block. Consequently
$$
 a\ge m+(1-m-b)/6,\qquad 14a\ge11m+2\ge24-44a .
$$
This gives $a\ge12/29$.

For nonadjacent $x,y$, the two opposite requirements $x\to v\to y$ and $y\to u\to x$ need not fit a common order. Instead use the four equiprobable source/sink assignments to $x,y$ as in Neon #11. Each outside vertex is compatible with at least one assignment, and a compatible DAG on at least half the compatible weight can be inserted. Thus $a\ge m+(1-m)/8$. With $m\ge2-4a$ this gives $a\ge5/12>12/29$.

### 2.2 · PROVED — packing number at most three

By §2.1 we need only consider $\nu=3$. If a cover of size at most three has two arcs sharing an endpoint, two vertices hit all triangles, so §2.1 applies. The remaining case has three disjoint cover arcs. Write $P$ for the six endpoints and $t_1\le t_2\le t_3$ for the lighter endpoint weights in the three pairs. Deleting one endpoint from each of two different pairs leaves only one book. Hence
$$
 t_1+t_2\ge s=1-2a,\qquad t_2\le a/3,\qquad
 t_1\ge1-7a/3 .
$$
The middle inequality uses an acyclic triple among the last four endpoints. Every four-set in $P$ weighs at least $2s$. If $D[P]$ has disconnected underlying graph, its components have even orders and a five-vertex DAG exists by the four-vertex observation. Hence $a\ge2s+t_1$, giving $a\ge9/22$.

**Finite lemma, PROVED by exhaustive check.** In the connected case $P$ contains a four-vertex DAG $R$ with connected underlying graph. Label the three arcs $0\to1,2\to3,4\to5$. Each of the other twelve pairs is absent or oriented in either direction, with at most nine additional arcs by planarity. The verifier enumerates all $435185$ assignments satisfying the edge bound. It sets aside $241$ disconnected assignments and $161900$ connected ones with a directed triangle taking one vertex of each pair. Each of the remaining $273044$ admits $R$. The check allows nonplanar instances within the edge bound. Connectivity is tested by reachability and acyclicity by successive sink deletion.

**Extension to arbitrary order.** Choose a leaf $r$ of a spanning tree of $R$, put $H=R-\{r\}$ and $z=w(R)$. Let $L$ comprise the vertices outside $R$ with no neighbor in $H$, and $\ell=w(L)$. Contracting the connected $H$ to one vertex shows its external neighborhood is $K_4$-minor-free, since a $K_4$ minor there would extend to a $K_5$ minor. This neighborhood includes $r$ and has weight $1-z+w(r)-\ell$. By Neon #11, Theorem 2.1,
$$
 \frac32a\ge1-z+w(r)-\ell .
$$
Also $H$ meets at least two cover arcs, so $D[L]$ has at most one remaining book. A DAG of weight at least $\ell/2$ there has a subset of weight at least $\ell/4$ with all its contacts to $r$ in one direction, assigning nonneighbors arbitrarily. This subset joins $R$ acyclically, since it has no contact with $H$. Therefore $\ell\le4(a-z)$ and
$$
 \frac32a \ge 1+w(r)+3z-4a
 \ge 1+(1-7a/3)+3(2-4a)-4a .
$$
It follows that $a\ge48/119$, proving $\vec\chi_f\le119/48<5/2$. No restriction on book size, other cycles or separating-triangle depth was used.

## 3. Closing the cyclic three-apex case

### 3.1 · PROVED — consistent probabilities for several insertion positions

Let $G$ be a partial 2-tree, equivalently a $K_4$-minor-free graph. Give each vertex one label $i$ from a set of positions, with desired probability $p_i$. We want a random induced forest in which adjacent selected vertices always have the same label. Complete $G$ to a 2-tree as in Neon #11, §2.1. For each edge $uv$ prescribe the joint inclusion probability
$$
 q_{uv}=\begin{cases}p_i/2&u,v\text{ both have label }i,\\0&\text{otherwise}.\end{cases}
$$
For a clique $C$ of size at most three, write $x_v=p_{i(v)}$. Give each pair the mass $q_{uv}$ on exactly that pair, singleton $v$ the mass $x_v-\sum_{u\in C-\{v\}}q_{uv}$, the empty set mass $1-\sum_{v\in C}x_v+\sum_{uv\in E(C)}q_{uv}$ and the full triple mass zero.

Whenever all these numbers are nonnegative, they define consistent clique laws. In particular, each edge law is determined by the same two singletons' marginals and joint inclusion on either side. Generate the first edge from its law and each new vertex conditionally on its parent edge by the triple law. Zero-probability conditions are never sampled. No triangle is selected, and a triangle-free induced subgraph of a chordal graph is a forest. Distinct labels have no selected edge between them. Deleting completion edges preserves the conclusions.

The following position vectors are given in twelfths.
$$
 (8),\quad (8,0),\quad(0,8),\quad (3,6,3),\quad (3,3,6,3).
$$
For three distinct labels we need their sum at most one. For two equal labels $i$ and one different $j$ we need $3p_i/2+p_j\le1$. For three equal labels we need $3p_i/2\le1$. The singleton masses are always nonnegative. The verifier reconstructs all 154 laws of sizes one through three.

Now take an ordered acyclic subset of apices, in topological order. An outside vertex fits a gap if every contact to its left comes from the apex and every contact to its right goes to the apex. Discard vertices fitting no gap and label each remaining vertex by a feasible gap of maximum probability. Apply the preceding construction. The selected forest in each gap can be topologically ordered there, and no arc connects selected vertices in different gaps. This supplies a unit-cost random DAG including the chosen apices. This simultaneous use of different positions is the extra freedom beyond the single common position in Neon #19.

### 3.2 · PROVED — cyclic apices, with and without planarity

Let $S$ induce $0\to1\to2\to0$, and let $D-S$ have treewidth at most two. Take a uniformly random one of these three ordered arcs and use $(1/4,1/2,1/4)$ on its gaps. Write $F$ for the outside vertices adjacent to all three apices.

* For a full-contact vertex encode the three incidences by $+$ for apex to vertex and $-$ for vertex to apex. A constant sign fits an extreme gap for all three arcs. Mixed signs give one middle gap, one extreme gap and one impossible order. Either case gives inclusion probability $1/4$.
* A vertex missing exactly one contact has sum of best gap probabilities at least $1$ over the three arcs. By rotation the four sign pairs on the other two contacts suffice to check this, and deleting further contacts only increases feasibility. Thus every vertex off $F$ has probability at least $1/3$.

Each apex has probability $2/3$. Weight this strategy by $3/2$ and the pure core strategy $(2/3)$ by $15/16$. The core receives at least $3/8+5/8=1$, giving cost $39/16$ without planarity.

For planar $D$, $F$ is independent, since an edge in it would complete a $K_5$ with $S$. In a second strategy keep the uniform ordered arc and insert **all** compatible members of $F$ independently of their positions, ignoring the rest of the core. Each member of $F$ is compatible with at least two arcs. Mix the first strategy with probability $8/9$ and this second one with probability $1/9$. The outside probability is at least
$$
 \min\left\{\frac89\cdot\frac13,\ \frac89\cdot\frac14+\frac19\cdot\frac23\right\}=\frac8{27}.
$$
With weight $3/2$ on this mixture and $5/6$ on the pure core, the coverage is at least $4/9+5/9=1$ on the core and one on the apices. **The planar cyclic bound is $7/3$.**

### 3.3 · PROVED — a transitive certificate and the full planar conclusion

Suppose the apices admit the topological order $012$ and $F$ is independent. We can complete the apex orientation transitively for this argument. The following rational certificate uses the construction of §3.1. The last two rows take only the indicated apices and all compatible members of $F$.

| Ordered apices | Gap probabilities in twelfths | Weight in units of $1/146$ |
|---|---|---:|
| none | $8$ | 117 |
| $0$ | $8,0$ | 36 |
| $2$ | $0,8$ | 36 |
| $01$ | $3,6,3$ | 40 |
| $12$ | $3,6,3$ | 40 |
| $012$ | $3,3,6,3$ | 56 |
| $1$ | compatible full contacts | 10 |
| $02$ | compatible full contacts | 14 |

For each of the $27$ vectors in $\{-,0,+\}^3$, with $0$ meaning no edge, sum the row weights times the best feasible probability, using zero for an impossible row. For the final two rows use the indicator of a full compatible vector. The verifier checks a sum of at least one in every case and checks the three apex sums. Total cost is $349/146$. In particular this applies to a planar transitive triangle, since $F$ is then independent.

If the apices form a directed path, completing the path cyclically gives the nonplanar $39/16$ bound even if the completion destroys planarity. An independent triple or a single arc plus an isolated apex also has such a completion. The two remaining types are the in-star and out-star, for which Neon #19, Theorem 1.2(2), gives $217/90<39/16$. These cases prove the claimed $39/16$ bound for **every** planar three-apex partial 2-tree. No restrictions on the incidence types are inferred from a drawing after completion.

## 4. A finite extension theorem for treewidth

### 4.1 · PROVED — all oriented partial 4-trees admit a $(7,3)$-dicoloring

A $(p,b)$-dicoloring assigns each vertex a $b$-subset of $p$ colors, with each color inducing a DAG. Weight each color class by $1/b$. A proper subgraph inherits the assignment. It suffices to orient a completion to a 4-tree arbitrarily on the added edges. A 4-tree starts at a $K_4$ and successively attaches a vertex to all four vertices of an existing $K_4$. Small graphs embed in the initial clique. Chordality reduces the requirement to forbidding monochromatic directed triangles.

For general $k,p,b$, record a decorated $k$-clique by its tournament and a sorted multiset of $p$ bit masks. Each mask lists the vertices carrying a particular color. Each vertex occurs $b$ times. A valid state has no mask containing a directed triangle. Given the $2^k$ possible orientations at a new vertex, a family of states is closed if for **each** orientation one can choose the $b$ new colors so the enlarged clique is valid and all $k$ new facets belong to the family. If every starting tournament has a state, closure supplies a coloring for every finite $k$-tree by induction. Quotienting by color permutations, vertex relabeling and global reversal is legitimate because all possible next orientations are tested. A chosen extension can always be carried back to the actual labels on the existing clique.

For $k=4,p=7,b=3$ impose two extra conditions on a valid state.

1. The four assigned color sets $C_v$ are distinct.
2. For each ordered cut $X,Y$ partitioning the four vertices,
   $$
   \left|\bigcup_{x\in X,\,y\in Y,\,x\to y}(C_x\cap C_y)\right|\le4.
   $$
   The union gives precisely the forbidden colors when the new vertex points to $X$ and receives arcs from $Y$.

For any initial tournament one may use $012,034,135,245$ as the four color sets, where each digit denotes a color. Each pair shares exactly one color and no triple shares a color. The finite closure check has the following counts.

| Representative, starting with all arcs increasing on $0,1,2,3$ | States satisfying the invariant |
|---|---:|
| No reversal | 373 |
| Reverse $02$ | 227 |
| Reverse $03$ | 153 |

The verifier registers all $64$ labeled tournaments from these representatives, generates all $577$ mask multisets, and finds $1079$ valid decorated states across the three representatives. For each of the $753$ invariant states it tests all $16$ orientations, searching the three-color choices for one valid extension with all four new facets satisfying the invariant. **All 12048 requirements pass.** Generation omits only equivalent choices within runs of equal masks, retaining prefixes of each run. This proves the result for unbounded order. An actual 4-tree on at least five vertices contains $K_5$, so the planar application concerns partial 4-trees.

### 4.2 · REFUTED / SEPARATED — the stronger fixed palette $(9,4)$

Start from **all** valid states for $(9,4)$ and repeatedly discard those failing the extension condition relative to the previous round. The exact sizes are
$$
 4023,\ 3278,\ 2309,\ 1103,\ 547,\ 272,\ 124,\ 1,\ 0 .
$$
This refutes a universal $(9,4)$ palette on oriented 4-trees. For a finite witness, at a root clique attach a different new vertex for each orientation and recursively attach all demands to all new facets, for eight levels. Use fresh vertices at each step. Any coloring restricts at the root to a state surviving eight rounds, by induction from the leaves. The count zero rules that out. This obstruction concerns a fixed denominator. It implies neither a fractional lower bound above $9/4$ nor a planar counterexample.

## 5. Global route — dual obstructions and two uniform regimes

### 5.1 · PROVED — stability of Borodin's ten pairs

Fix an acyclic proper five-coloring from [Borodin's theorem](https://www.sciencedirect.com/science/article/pii/0012365X79900773). For each two-color set $B$ write $V_B$ for its union of classes. Define
$$
 \epsilon=a-2/5,\qquad \delta_B=a-w(V_B),\qquad
 \sum_B\delta_B=10\epsilon .
$$
The last identity follows since each vertex appears in four pairs. All deficits are nonnegative.

For a vertex $v$ outside $V_B$ define its outward gain by
$$
 g_B(v)=\left(w(v)-w(N^+(v)\cap V_B)\right)_+ .
$$
Choose the two of the three outside colors with the largest total gains, and take the vertices $X$ of positive gain in those two colors. Delete $N^+(X)\cap V_B$ and add $X$. The induced subgraph on $X$ is a forest, as is what remains of $V_B$. There is no arc from $X$ to the remainder. Overlap in the deleted neighborhoods only helps. The improvement is at least two thirds of the total gain, giving
$$
 \sum_B\sum_{v\notin V_B}g_B(v)\le15\epsilon. \tag{1}
$$
The reverse orientation gives the inward version. In fact for any $X$ from two outside colors the same argument gives $w(X)-w(N^+(X)\cap V_B)\le\delta_B$.

A consequence for **every finite** planar orientation of order $n\ge1$ is
$$
 a\ge\frac25+\frac1{10(2^n-1)}. \tag{2}
$$
Take a deletion order $v_1,\ldots,v_n$ with at most five later neighbors at each step, by Euler's formula. At least one direction has at most two later neighbors. Choose two colors other than the vertex's own avoiding the later neighbors in that direction. Deleting all earlier vertices of this pair permits insertion of $v_i$ as a source or sink. Thus $w(v_i)\le\sum_{j<i}w(v_j)+10\epsilon$. Iterating the prefix recurrence proves (2). This estimate tends to $2/5$ and leaves the supremum question open.

### 5.2 · PROVED — a weighted transfer from a cardinality theorem

Let $Z$ be the vertices seeing at most two different out-neighbor colors. Let $U$ consist of vertices of outdegree three seeing three different out-neighbor colors. Write $q=w(V\setminus(Z\cup U))$. For $v\in Z$ one pair in (1) pays its entire weight. For $v\in U$, pair the color of each out-neighbor $u$ with the unique missing color other than the color of $v$. These are three distinct pairs, each having only the designated out-neighbor of $v$. Therefore
$$
 w(Z)+\sum_{v\in U,\ v\to u}(w(v)-w(u))_+\le15\epsilon. \tag{3}
$$

The unweighted input is [Dreyer, *Feedback vertex sets in oriented graphs*, Corollary 9](https://arxiv.org/pdf/2607.13895), which gives an induced DAG on at least $4n/9$ vertices in every planar orientation. Only this weaker form of the corollary is needed. Applying the cardinality result once to the whole graph would not establish a weighted result.

Here is a general transfer. Suppose a hereditary class has unweighted DAG fraction $\rho$. Keep the positive-weight vertices of $U$. For $r>1$ choose $\theta$ uniformly in $[1,r)$ and partition these vertices by weight into bins $[\theta r^k,\theta r^{k+1})$ for $k\in\mathbb Z$. Within each bin a DAG captures at least $\rho/r$ times the bin weight. For every arc from a higher to a lower bin delete its lighter endpoint if selected. Surviving arcs between bins go strictly upwards, so the union is acyclic.

For weights $h>l>0$, the expected number of boundaries in $(l,h]$ is at most $r(h-l)/((r-1)l)$. On $[r^k,r^{k+1})$ the one boundary has density $1/((r-1)r^k)$, bounded by $r/((r-1)l)$ wherever the interval meets $(l,h]$. Integration proves the estimate. With $G$ the sum in (3), the expected deletion cost is at most $rG/(r-1)$. Hence
$$
 a\ge\frac{\rho}{r}(1-q-w(Z))-\frac r{r-1}G
   \ge\frac{\rho}{r}(1-q)-\frac{15r}{r-1}\epsilon . \tag{4}
$$
This uses just one direction of the gradient. With $\rho=4/9$ and $r=19/18$,
$$
 286\epsilon\ge\frac2{95}-\frac8{19}q.
$$
If $\Delta^+\le3$, then $q=0$, giving $a\ge1087/2717$. Reversal gives the same for $\Delta^-\le3$. This applies more generally whenever the higher-outdegree vertices see at most two out-neighbor colors in the chosen coloring. One may first discard all arcs belonging to no chordless directed cycle, because every cyclic induced subgraph contains a shortest directed cycle.

**Necessary condition for the unresolved case.** Along any sequence with $a\to2/5$, for *every* acyclic five-coloring the limiting lower mass of vertices of outdegree at least four seeing at least three out-neighbor colors is at least $1/20$, and likewise for the reverse orientation. These two masses need not live on the same vertices. Euler's unweighted degree bound gives no contradiction to these weighted requirements.

### 5.3 · PROVED — simultaneous flows force high weighted edge density

This argument needs only a partition into five classes in which every two classes induce a DAG. Use the same deficits and count only arcs between distinct classes. Write
$$
 M_w=\sum_{uv\text{ crossing classes}}\min(w(u),w(v)).
$$
I claim
$$
 M_w\ge18/7-15\epsilon . \tag{5}
$$
In particular, for a planar graph of maximum average degree at most five, $\vec\chi_f\le42/17$. More generally, if the graph of crossing edges has maximum average degree $d<36/7$, then $a\ge2/5+(18/7-d/2)/15$.

For each of the 30 ordered disjoint pairs of color pairs $A,B$, use the bipartite graph of arcs $V_A\to V_B$. A vertex cover leaves a DAG on the remaining vertices of $V_A\cup V_B$, since the only remaining cross arcs go in the other direction. By weighted bipartite matching duality there is a fractional matching, with vertex capacities $w$, of value at least $w(V_A)+w(V_B)-a$. Thus the total unused capacity at the tails is at most $\delta_B$ and at the heads at most $\delta_A$. Each color pair has three disjoint partners, so summed over all 30 problems and both roles the unused capacity is at most $6\sum_B\delta_B=60\epsilon$.

Order vertices by increasing weight, breaking ties arbitrarily. At each vertex treat the tail and head roles separately. In either role let $H$ be the set of other colors seen at **higher** neighbors in that role, and $t=|H|$. The role has twelve matching problems, indexed by an own-side partner color $j$, an unused color $l$ and the remaining opposite pair $P$. Give the matched mass a multiplier $L(H,P,j,l)$ from the following integer table. The row is $|P\cap H|$ and the column records the membership bits of $j,l$ in that order.

| | $00$ | $01$ | $10$ | $11$ |
|---|---:|---:|---:|---:|
| $0$ | 9 | 19 | 7 | 21 |
| $1$ | −1 | 1 | −1 | 9 |
| $2$ | −11 | −3 | −7 | 1 |

Put $\beta=(0,36,44,28,24)$. For each role add a bonus $t\beta_t w(v)$. The twelve multipliers sum to $108-t\beta_t$. Thus the total over both roles would be $216$ at full capacity, and is at least $216-21\cdot60\epsilon$ with the actual matchings, since no multiplier exceeds $21$.

Charge one bonus $\beta_t w(v)$ to one higher incident arc for each color in $H$. An arc receives such a charge only at its lower endpoint. Name the lower color $0$ and the higher color $1$, and denote the corresponding role sets by $H,K$. We have $1\in H$. The six possible matching uses each have mass at most the lower endpoint weight. Their two endpoint coefficients combine before taking the positive part. The needed bound per unit of that weight is
$$
 \beta_{|H|}+\sum_{(j,k,l)\in\mathrm{Perm}(2,3,4)}
 \left[L(H,\{1,k\},j,l)+L(K,\{0,j\},k,l)\right]_+\le84 .
$$
The verifier checks the sixteen role identities and all $8\cdot16$ choices of $H,K$ in this inequality. Interchanging the direction of the arc just exchanges the role names. Consequently $84M_w\ge216-1260\epsilon$, proving (5). Integrating the number of crossing edges in the superlevel sets of $w$ bounds $M_w$ by half the maximum average degree. For degree bound five, (5) gives $\epsilon\ge1/210$, or $a\ge17/42$. General planarity gives only $M_w\le3$, leaving room for (5).

### 5.4 · PROVED — a four-color criterion in terms of square packings

Take any proper four-coloring of the underlying planar graph. On each of its six pairs of colors, put arc capacity $c(uv)=\min(w(u),w(v))$. Let $M_w=\sum_{uv}c(uv)$. The layer identity
$$
 M_w=\int_0^\infty |E(G[\{v:w(v)\ge t\}])|\,dt\le3
$$
follows from planarity. In each pair a minimum-cost feedback arc set has cost equal to the maximum total weight of a fractional packing of directed cycles with these arc capacities. This is the planar dual of weighted Lucchesi–Younger, using the integral directed-cut cover polyhedron in [Schrijver, §8, system (7)](https://ir.cwi.nl/pub/10149/10149D.pdf#page=38). Working componentwise, directed cycles correspond to directed bonds of the plane dual, and it suffices to meet minimal directed cuts. Equivalently one can use integer capacities after scaling rational data and pass by continuity. Deleting a lighter endpoint of each chosen arc leaves a DAG at no greater cost.

Let $Q_4$ be the total packing weight on cycles of length four in the six optimal packings, and $P$ their total weight on all cycles. The pairs are bipartite and partition the arcs, so $6P-2Q_4\le M_w$. Summing the six remaining DAG weights gives
$$
 6a\ge 3-P\ge 3-M_w/6-Q_4/3 . \tag{6}
$$
In particular, if no bichromatic directed four-cycle occurs, $a\ge5/12$. This includes 5-connected planar triangulations. A bichromatic square would have no chord, and a chordless square in a plane triangulation must have vertices on both sides, giving a four-vertex cut. More generally there is no need to exclude separating triangles. It suffices that no directed square is induced in the underlying graph, since a chord would join equal colors.

If all the bichromatic directed squares are mutually vertex-disjoint, each is packed to at most its minimum vertex weight, so $Q_4\le1/4$ and $a\ge29/72$. In general (6) requires $Q_4\ge3/10-18\epsilon$ for every four-coloring when $a=2/5+\epsilon$. No bound keeping this quantity uniformly below $3/10$ has been established here.

### 5.5 · REFUTED / SEPARATED — two direct random selections

The rule that keeps a vertex when it precedes all in-neighbors or all out-neighbors in a uniform order gives a DAG, by examining the last vertex of a hypothetical directed cycle. Its marginal is
$$
 \frac1{d^-+1}+\frac1{d^++1}-\frac1{d^-+d^++1}.
$$
At a $(3,3)$ vertex this is $5/14<2/5$, already realizable at the center of a planar star. This separates that rule alone. It says nothing against a subsequent augmentation.

Likewise, simply retaining alternate outer-face peeling layers and applying the $2/3$ partial 2-tree law separately to the retained layers guarantees only $1/3$ per vertex. Each layer is outerplanar, and an edge cannot skip an entire layer since a neighbor of a deleted outer vertex becomes exposed. Two disconnected retained layers therefore cause no cycle issue. The missing ingredient for this calculation is coverage across consecutive layers.

## 6. The directed-triangle covering ratio

For context, [McDonald, Puleo and Tennenhouse, Theorem 1.1 and Conjecture 1.2](https://arxiv.org/pdf/1806.08809) prove $\tau<2\nu$ for positive packing number even in directed multigraphs and pose the $3/2$ bound. The [Cooper–Grzesik–Kabela–Král’ asymptotic theorem](https://arxiv.org/pdf/1909.07120) gives $\tau\le(9/5)\nu+o(n^2)$. The repository's $\phi$ bound with a small fractional cover concerns fractional packing. Replacing that parameter by an integral packing requires another argument.

### 6.1 · PROVED — sharp weighted theorem with a private arc in each triangle

A private arc belongs to just one member of the triangle family under consideration. For any subfamily of directed triangles in which each row has a private arc, the following bound holds.
$$
 \boxed{\tau(c,d)\le\frac32\nu(c,d)
 \quad\text{for all nonnegative integer costs and demands.}}
$$
Remove rows containing a zero-cost arc. They can be covered for free in any multiplicity, and their packing variables vanish. Choose one private arc per remaining row. Form a graph $J$ whose vertices are the other, retained arcs. Each row gives an edge joining its two retained arcs. No chosen private arc is retained in another row. Two arcs in a directed triangle uniquely determine the third, so $J$ is simple. Write $b_v$ for the cost of retained arc $v$ and $\lambda_e$ for that of the private arc of row $e$.

Two properties of $J$ are used.

* An edge of $J$ joins consecutive arcs of a directed two-step path. Thus every directed cut in the original orientation selects an independent set of $J$.
* $J$ is triangle-free. Three pairwise incident underlying edges form a star or a triangle. At a star two directions agree at the center, so those two arcs cannot be consecutive. In the triangle case all three must form a directed triangle. The closing arc of an adjacent pair in $J$ is private and was discarded, contradicting its retention.

**Independent-set estimate.** For any nonnegative integer weighting $h$ on any induced subgraph of $J$ with sum $B$, the maximum independent weight is at least $B/4$, and at least $(B+3)/4$ when $B$ is odd. The first claim follows by taking an independent fair bit at every original vertex and selecting arcs going from bit zero to bit one. For the second claim ignore zero weights and work component by component. It suffices to obtain the improvement in one odd-weight component.

Use $B$ temporarily for the weight of such a component and $r$ for the number of original endpoints of its retained arcs. Their underlying graph is connected because adjacency in $J$ requires a common endpoint. If $r<B$, use a uniformly random balanced split of these $r$ endpoints. Each arc goes from the first part to the second with probability
$$
 \frac{\lfloor r/2\rfloor\lceil r/2\rceil}{r(r-1)}
 \ge\frac{r+1}{4r}.
$$
The expected independent weight exceeds $(B+1)/4$. Integrality and odd $B$ give at least $(B+3)/4$. If $r\ge B\ge5$, a spanning tree has at least $B-1$ arcs of positive weight. Its bipartition in the better direction selects at least $(B-1)/2\ge(B+3)/4$. For $B=1,3$ use a heaviest vertex or, for three unit vertices, a nonadjacent pair by triangle-freeness. This proves the estimate.

**Replacing the dual rows.** An integer packing is exactly a capacitated $b$-matching in $J$ with objective $\sum_e d_e y_e$. Use the capacitated matching theorem in [Schrijver, *Min-Max Results in Combinatorial Optimization*, p. 466, system (15)](https://ir.cwi.nl/pub/10149/10149D.pdf#page=28). The convex hull is described by $0\le y\le\lambda$, the vertex capacities $y(\delta(v))\le b_v$, and the inequalities
$$
 y(E[U])+y(F)\le\left\lfloor\frac{B+L}{2}\right\rfloor,\qquad
 U\subseteq V(J),\quad F\subseteq\delta(U),\quad B=b(U),\quad L=\lambda(F).
$$
Here $E[U]$ denotes the internal edges and $\delta(U)$ the crossing edges. This system is totally dual integral. Thus the maximum packing value equals the cost of an **integer** multiset of upper-bound rows whose coefficients at each $e$ sum to at least $d_e$. Lower-bound multipliers can be dropped, leaving this inequality.

One vertex row is implemented by its retained arc, and one edge-capacity row by its private arc. For a displayed inequality take an independent set $I\subseteq U$, buy all retained arcs in $U\setminus I$ and the private arcs for those edges of $F$ whose endpoint in $U$ belongs to $I$. This covers every required edge, costing
$$
 B-\sum_{v\in I}\left(b_v-\lambda(F\cap\delta(v))\right).
$$
For $h_v=(b_v-\lambda(F\cap\delta(v)))_+$, the total is at least $B-L$, and we may omit any vertices of zero score from $I$. The independent-set estimate bounds the cost by $(3B+L)/4$. This is at most $(3/2)\lfloor(B+L)/2\rfloor$ if $B+L$ is even or $L\ge2$. Two odd-parity cases remain.

* If $L=0$, the odd estimate gives saving $(B+3)/4$, as required.
* If $L=1$, $B$ is positive even. The capacities on retained vertices are positive integers, so subtracting the one unit leaves total $B-1$ with no negative entry. The odd estimate gives saving at least $(B+2)/4$, more than the required $B/4$.

Superpose the replacements in their integral multiplicities. This proves the weighted result without a fractional-to-integral substitution for $\nu$. On $I(5,2)$ with arcs of steps one and two modulo five, the step-one arcs are private and $J=C_5$. Unit data give $\tau=3,\nu=2$, attaining the factor.

### 6.2 · PROVED — gluing pieces along a shared arc for unit demands

Suppose two triangle subfamilies have disjoint rows and arc supports intersecting only in $e$. Fix the other capacities and let the shared capacity be $b$. For family $i$, let $d_i$ be its optimum cover cost when $e$ is free and $d_i+\Delta_i$ its cost when $e$ is forbidden. For unit demands it suffices to buy an arc at most once. Thus $\tau_i(t)=d_i+\min(t,\Delta_i)$. It follows that
$$
 \tau=d_1+d_2+\min(b,\Delta_1+\Delta_2)
     =\max_{t=0,\ldots,b}\big(\tau_1(t)+\tau_2(b-t)\big).
$$
The last equality uses integral thresholds. Also $\nu=\max_t(\nu_1(t)+\nu_2(b-t))$ by splitting the used capacity and any slack. Any common factor bound valid for every integer capacity therefore survives this gluing. Iteration allows TU pieces and pieces of §6.1 even when privacy fails globally. The statement is about the actual triangle family, so every row must be accounted for in a piece. The splitting proof here uses unit demands.

### 6.3 · REFUTED / SEPARATED — neither exact ratio controls the fractional dichromatic number

There are orientations with unbounded $\vec\chi_f$ in **both** of the following classes, with every arc in a directed triangle.

* All triangle incidence rows have disjoint arc supports, so the matrix is TU and $\tau=\nu$.
* Each directed triangle has a private arc, each arc is in at most two triangles, and $\tau=(3/2)\nu$ exactly.

Here is a common construction. For $k=3$ or $5$ choose a $k$-uniform hypergraph on $n$ vertices with no two hyperedges sharing two vertices, no Berge triangle and independence number less than $s=\lceil n^{39/40}\rceil$. A Berge triangle consists of three distinct hyperedges containing the three respective pairs of three distinct vertices.

For completeness, take independent hyperedges with probability $n^{5/4-k}$. The expected number of pairs sharing at least two vertices is $O(n^{2k-2}n^{2(5/4-k)})=O(n^{1/2})$, and that of Berge triangles is $O(n^{3k-3}n^{3(5/4-k)})=O(n^{3/4})$. By Markov's inequality there are fewer than $n$ defects with probability tending to one. Every fixed $s$-set contains an expected $\Omega(n^{5/4-k/40})=\Omega(n^{9/8})$ hyperedges, where the last bound uses $k\le5$. The binomial lower-tail bound at half the mean $\mu$ is $\exp(-\mu/8)$, so a union bound over at most $2^n$ sets gives more than $n$ edges in every $s$-set with probability tending to one. Delete one edge per defect. Every $s$-set still contains an edge.

On each remaining hyperedge orient the complete graph as a directed triangle for $k=3$ or as $I(5,2)$ for $k=5$. Linearity makes the arc sets disjoint. Any graph triangle using two edges of a block is wholly in that block by uniqueness of the remaining pair. A triangle using three blocks would be a Berge triangle. Thus both packing and cover add exactly over the blocks. Every induced DAG avoids containing any full hyperedge, so it has fewer than $s$ vertices and $\vec\chi_f\ge n/(s-1)\to\infty$. Removing isolates if present does not change the fractional dichromatic number. The examples explain why the planar input in §2 cannot be replaced merely by matrix integrality.

## 7. Verification and remaining questions

From the repository root run

```bash
python3 -B tools/audit_zero_float.py studies/targets/nl/astra115_planar_c3_tu_breaks_borodin/verify_astra115.py
```

The script checks the two transversal matrices and the five-pair distribution, the gap laws and all incidence types, the six-endpoint lemma, both palette results, the transport multipliers, the sharp tournament and $241056$ weighted replacements of matching inequalities on its auxiliary graph, and the rational constants. The endpoint enumeration, the finite palette closure and elimination, and the multiplier inequalities are parts of the proofs. The other checks supplement the general arguments. In particular, the blossom tests do not certify arbitrary capacities by extrapolation.

The repository audit returned exit code 0 and `ALL PASSED` with 4683 AST nodes, standard-library imports only, zero float or complex literals, zero raw division operators, zero warnings and no `__pycache__`.

**GENUINELY OPEN here.** The bounds for bounded packing, low treewidth, restricted directions and restricted squares do not cover all planar orientations. A hypothetical sequence approaching $5/2$ must meet the simultaneous weight and square-packing conditions in §5. The private-arc reduction leaves unrestricted families with triangles having all three arcs shared and no applicable decomposition. I have neither a proof nor a counterexample to the unrestricted $3/2$ claim.

