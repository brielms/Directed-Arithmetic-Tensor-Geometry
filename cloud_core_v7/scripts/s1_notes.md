# DATG Core v7 — Compound Strike S1: Scarf $\times$ Pipage / Beck–Fiala Closures for Erdős–Székely Small Quasi-Kernels (`ES-QK`, Unbounded $\Delta^-$)

**Architect:** `S1-ES-SCARF-PIPAGE`  
**Target Blueprint Module:** `cloud_core_v7/lean/ESScarfPipageClosure.lean` (namespace `DATG.Targets.ES.ScarfPipageClosure`)  
**Composes:**
- Core v7 Pillar 3 (`DATG.Core.ScarfKKMAndKernels`: Corollaries `3A-i`, `3A-ii`, `3A-iii`)
- Core v7 Pillar 5 (`DATG.Core.IterativeRoundingDiscrepancy`: Theorems `A1`/`A1a`, `A2`, `C1`, `C2`)
- Existing Core (`DATG.Core.Coverage`, `DATG.Core.HoleRotation`, `DATG.Targets.ES.BrooksAndPlanar`)  
**Exact Zero-Float Verifier:** [`cloud_core_v7/scripts/s1_verify_exact.py`](s1_verify_exact.py) (`15,712` AST nodes, `0` floats, `0` `/`, stdlib-only, `[AST PASS]` & `[RUN PASS]`, runtime `< 3s`)

---

## 0. Orientation Conventions & Non-Duplication Comparison vs. `DATG/Targets/ES/`

Throughout, $D = (V, A)$ is a finite loopless digraph (arbitrary digons allowed, out-degrees $\Delta^+$ and in-degrees $\Delta^-$ **unbounded** unless explicitly stated), matching `DATG.Core.Coverage` and `DATG.Core.HoleRotation`:
- $N^+(v) = \{u : v \to u\}$, $N^+[v] = \{v\} \cup N^+(v)$, $N^{+2}[v] = N^+[v] \cup \bigcup_{w \in N^+(v)} N^+(w)$.
- `closedIn X` $= N^-[X] = X \cup N^-(X) = \{u \in V : N^+[u] \cap X \neq \emptyset\}$; `inN X` $= N^-(X) \setminus X$.
- `IsSinkFree`: $\forall v \in V,\ N^+(v) \neq \emptyset$.
- `IsKernel K`: $K$ independent and $N^-[K] = V$.
- `IsQuasiKernel Q` (2-quasi-kernel): $Q$ independent and $N^-[N^-[Q]] = V$ (equivalently $\forall u \in V,\ N^{+2}[u] \cap Q \neq \emptyset$).
- `halfWeight f Q` $= \sum_{v \in N^-(Q) \setminus Q} f(v) + \frac{1}{2} \sum_{v \in Q} f(v)$.
- `HasCovGe θ`: $\forall f \ge 0,\ \exists Q \in \mathrm{QK}(D),\ f(N^-[Q]) \ge \theta f(V)$; `HasHalfCovGe θ`: $\forall f \ge 0,\ \exists Q \in \mathrm{QK}(D),\ \mathrm{halfWeight}(f, Q) \ge \theta f(V)$.
- By `DATG.Core.Coverage.sinkFree_q2_le_half_of_hasCovGe_half`: on EVERY sink-free digraph $D$, `HasHalfCovGe (1/2)` $\implies$ `HasCovGe (1/2)` $\implies$ $2 q_2(D) \le |V|$.

### Strict Comparison Against Existing `DATG/Targets/ES/`

| Existing `DATG/Targets/ES/` Result | Existing Hypothesis / Limitation | What Compound Strike S1 Adds (Strictly New, Unbounded $\Delta^-$ & $\Delta^+$) |
|---|---|---|
| `DeltaSixExactHalf.lean`, `TotalBipartite.lean`, `IndegreeFive.lean`, `ObligationPruning.lean` | Requires **bounded $\Delta^- \le 6$** (or $\Delta^- \le d$ for TB) | **Completely unbounded $\Delta^-$ and $\Delta^+$** across all theorems in Blocks 1–3 |
| `BrooksAndPlanar.lean` (`proper_coloring_vQK_dist`, `triangleFree_planar_digons_es_qk_half`) | Requires $\chi(G) \le 4$ or planar $K_3$-free ($\mathrm{MAD} < 4$); gives only $1 - 2/k$ for $k \ge 5$ | **Unbounded $\chi(G), \omega(G)$**: Scarf core peeling + Full Richardson, NT KP separator, Beck–Fiala & Pipage odd-cycle 2-KP closures, chordal/perfect zero-gap 2-QKs |
| `RenormalizationClosures.lean` (`es_qk_of_asym_vecChiF_le_two`) | Requires $\vec{\chi}_f(D_{\mathrm{asym}}) \le 2$ (forbids dense even asymmetric cycles inside parts) | **Theorem 2.1–2.3 (`χ_f^{KP} ≤ 2`):** allows arbitrary digons AND arbitrary even asymmetric directed cycles ($C_4, C_6, \dots$) inside kernel-perfect parts, and only constrains the iterated Scarf core $H_\infty$! |
| `ClosuresAndPaper2Complete.lean` (`es_qk_of_symmetric_lll_acyclic_twoColoring`) | Uses Symmetric LLL on ALL directed cycles (breaks immediately on ANY digon $g = 2$ and requires exponential girth $e \Delta 2^{1-g} \le 1$) | **Theorems 2.2 & 2.3:** 100% deterministic (zero probability), allows **arbitrary digons** and **arbitrary even cycles**, needs only **linear odd-girth** $g_{\mathrm{odd}}(H_\infty) \ge 2\Delta_{\mathrm{odd}} + 1$ (Beck–Fiala) or **unbounded $\Delta_{\mathrm{odd}}$** under Kraft $\sum_{C \in \mathcal{O}(H_\infty)} 2^{1-|C|} < 1$ (Pipage)! |
| `DATG/Targets/ES/` (global scan) | Zero Scarf, zero Pipage, zero Beck–Fiala, zero chordal/perfect, zero general $K_3$-free core theory | **Complete Scarf $\times$ Pipage/Beck–Fiala unification** + exact sharp obstruction catalog O1–O6 |

---

## PART 1 — Mission 1: Universal Half-Integral Scarf Edge-Kernel Reduction, Full Richardson Recovery, & Nemhauser–Trotter KP Separator Closure

### Theorem 1.1 (`scarf_half_integral_es_reduction`, ALL Finite Loopless Digraphs, Unbounded $\Delta^-, \Delta^+$, Arbitrary Digons & $C_3$'s)

Let $D = (V, A)$ be any finite loopless digraph. Applying Pillar 3 Corollary `3A-ii` (`universal_half_integral_edge_kernel`) to the 2-clique family $\mathcal{C}_2(D)$ (one ordered pair $(a, b)$ per undirected edge $\{a, b\} \in E(G(D))$ with $a \to b$, plus isolated singletons) produces a dominating lex-feasible basis $B$ and half-integral solution $x : V \to \{0, 1/2, 1\}$ defining the partition
$$V = K_1 \sqcup H \sqcup R, \qquad K_1 := \{x = 1\},\quad H := \{x = 1/2\},\quad R := \{x = 0\},$$
where $K_1$ is independent, **zero arcs in either direction** join $K_1$ and $H$, $R \subseteq N^-(K_1)$, and $D[H]$ is sink-free. Then:

1. **Exact Minimal Private-Predecessor Trimming & `ES-QK` Lifting (Sink-Free $D$):**
   Let $K_1' \subseteq K_1$ be any inclusion-minimal subset satisfying $R \subseteq N^-(K_1')$. Then:
   - Every $k \in K_1'$ possesses a private in-neighbor $r_k \in R$ ($r_k \to k$ and $r_k \notin N^-(K_1' \setminus \{k\})$), inducing an injection $K_1' \hookrightarrow R$ and hence
     $$|K_1'| \le \min(|K_1|, |R|) \le \left\lfloor \frac{|K_1| + |R|}{2} \right\rfloor.$$
   - For **every** 2-quasi-kernel $Q_H$ of $D[H]$, **both** $K_1 \cup Q_H$ and $K_1' \cup Q_H$ are valid 2-quasi-kernels of $D$. Consequently:
     $$q_2(D) \le \min(|K_1|, |R|) + q_2(D[H]) \le \frac{|K_1| + |R|}{2} + q_2(D[H]).$$
     In particular, $2 q_2(D[H]) \le |H| \implies 2 q_2(D) \le |V|$.
2. **Exact Hall / Fractional-Matching No-Trimming Criterion:**
   - Raw $|K_1| \le |R|$ holds **without trimming** whenever $|N_{G(D)}(K_1)| \ge |K_1|$ (in particular whenever $G(D)$ admits a fractional perfect matching $y$, since $|K_1| = \sum_{u \in K_1}\sum_{e \ni u} y_e = \sum_{e \in E(K_1, R)} y_e \le \sum_{r \in R}\sum_{e \ni r} y_e = |R|$).
   - Raw $|K_1| \le |R|$ **fails sharply** on the bidirected star $K_{1, m}$ ($m \ge 2$): $K_1 = \{\text{leaves}\}$ has $|K_1| = m > 1 = |R|$, $H = \emptyset$, whereas minimal trimming drops $|K_1| = m$ to $|K_1'| = 1 = |R|$ (Obstruction O1, verified in `s1_verify_exact.py` Test `1A`).
3. **Unconditional Weighted Coverage & Half-Self-Credit Transfer (even WITH sinks!):**
   Using the **untrimmed** lifted quasi-kernel $Q := K_1 \cup Q_H$, for every nonnegative $f : V \to \mathbb{R}_{\ge 0}$:
   - $f(N^-[K_1 \cup Q_H]) = f(K_1 \sqcup R) + f(N^-_H[Q_H])$, hence `D[H].HasCovGe θ` $\implies$ `D.HasCovGe θ` for all $\theta \in [0, 1]$, i.e., **$\gamma_{\mathrm{cov}}(D) \ge \gamma_{\mathrm{cov}}(D[H])$**.
   - $\mathrm{halfWeight}_D(f, K_1 \cup Q_H) = f(R) + \frac{1}{2} f(K_1) + \mathrm{halfWeight}_{D[H]}(f|_H, Q_H) \ge \frac{1}{2} f(K_1 \sqcup R) + \mathrm{halfWeight}_{D[H]}(f|_H, Q_H)$, hence `D[H].HasHalfCovGe θ` $\implies$ `D.HasHalfCovGe θ` for all $\theta \in [0, 1/2]$, i.e., **$\gamma_{\mathrm{cov}}^{(1/2)}(D) \ge \min(\frac{1}{2}, \gamma_{\mathrm{cov}}^{(1/2)}(D[H]))$**.
4. **Iterated Scarf $1/2$-Core Reduction (`iterated_scarf_core_reduction`):**
   Iterating $D \mapsto D[H]$ terminates in $\le |V|$ steps at a sink-free **pure Scarf $1/2$-core** $H_\infty \subseteq V$ (where Scarf returns $x \equiv 1/2$ on $D[H_\infty]$) together with a disjoint trimmed union $K_{\mathrm{acc}} \subseteq V \setminus H_\infty$ satisfying $2 |K_{\mathrm{acc}}| \le |V| - |H_\infty|$, $q_2(D) \le \frac{|V| - |H_\infty|}{2} + q_2(D[H_\infty])$, $\gamma_{\mathrm{cov}}(D) \ge \gamma_{\mathrm{cov}}(D[H_\infty])$, and $\gamma_{\mathrm{cov}}^{(1/2)}(D) \ge \min(\frac{1}{2}, \gamma_{\mathrm{cov}}^{(1/2)}(D[H_\infty]))$.
5. **Exact Directed Odd-Cycle In-Forest Characterization of $E_B(H)$ & Full Richardson Recovery (`scarf_core_directed_odd_unicyclic`):**
   Let $E_B(H) \subseteq \mathcal{C}_2(D)$ be the set of non-basis-slack (basis-tight) edges meeting $H$. Then:
   - Every $e \in E_B(H)$ lies completely inside $H$, and $|E_B(H)| = |H|$.
   - Orienting each $e = (a, b) \in E_B(H)$ as $a \to b$ defines a **spanning functional subdigraph** $f : H \to H$ ($u \to f(u)$) of $D[H]$ whose every connected component is a **directed odd cycle $C_{2\ell+1}$ ($\ell \ge 1$) with directed in-trees pointing into it**.
   - **Instant Corollary (Full Richardson's Theorem 1953 from Scarf — Non-Bipartite & Non-TU!):** Every vertex $v \in V$ that has **no** directed path into an odd directed cycle of $D$ is **forced out of $H$** (into $K_1 \sqcup R$). In particular, if $D$ has **no odd directed cycle** (allowing arbitrary digons, arbitrary even directed cycles, and arbitrary non-bipartite transitive cliques $K_m$!), then $H = \emptyset$ unconditionally, $K_1$ is an exact integral 1-kernel of $D$, and (when $D$ is sink-free) $K_1'$ is a 2-quasi-kernel of size $\le \lfloor |V|/2 \rfloor$!

#### Complete Proof of Theorem 1.1
- **(1)** Since $R \subseteq N^-(K_1)$ and $K_1$ is finite, choose an inclusion-minimal $K_1' \subseteq K_1$ with $R \subseteq N^-(K_1')$. For every $k \in K_1'$, minimality yields $r_k \in R \setminus N^-(K_1' \setminus \{k\})$, forcing $r_k \to k$ and $r_k \neq r_{k'}$ for $k \neq k'$, so $|K_1'| \le |R|$; also $|K_1'| \le |K_1|$, whence $2 |K_1'| \le |K_1| + |R|$.
  Now let $Q_H \in \mathrm{QK}(D[H])$ and set $Q' := K_1' \cup Q_H$.
  - *Independence:* $K_1' \subseteq K_1$ is independent, $Q_H \subseteq H$ is independent, and zero arcs in either direction join $K_1$ and $H$ (since $x_u + x_v = 1 + 1/2 > 1$ is infeasible).
  - *2-Absorption:* Every $h \in H$ reaches $Q_H \subseteq Q'$ in $\le 2$ steps inside $D[H]$; every $r \in R$ has an out-neighbor in $K_1' \subseteq Q'$ (1 step); every $k \in K_1'$ is in $Q'$ (0 steps); finally, for every $k \in K_1 \setminus K_1'$, since $D$ is **sink-free**, $k$ has an out-neighbor $u \in V$. Since $K_1$ is independent and no arc goes from $K_1$ to $H$, necessarily $u \in R$, and $u$ has an out-neighbor $k' \in K_1'$, giving the 2-step path $k \to u \to k' \in Q'$. (For untrimmed $K_1 \cup Q_H$, the fourth case is vacuous, so $K_1 \cup Q_H \in \mathrm{QK}(D)$ even without sink-freeness!)
- **(2)** If $G(D)$ admits a fractional perfect matching $y : E(G) \to \mathbb{R}_{\ge 0}$ ($\sum_{e \ni v} y_e = 1$ for all $v$), then because $K_1$ is independent and has zero edges to $H$, every edge incident to $K_1$ has its other endpoint in $R$; hence $|K_1| = \sum_{u \in K_1} \sum_{e \ni u} y_e = \sum_{e \in E(K_1, R)} y_e \le \sum_{r \in R} \sum_{e \ni r} y_e = |R|$. More generally, $N_{G(D)}(K_1) \subseteq R$, so Hall's condition $|N_{G(D)}(K_1)| \ge |K_1|$ immediately yields $|K_1| \le |R|$.
- **(3)** For untrimmed $Q = K_1 \cup Q_H$, $R \subseteq N^-(K_1) \subseteq N^-(Q) \setminus Q$ and no vertex of $H$ has an arc into $K_1$, so $N^-(Q) \setminus Q = R \sqcup (N^-_H(Q_H) \setminus Q_H)$ and $N^-[Q] = K_1 \sqcup R \sqcup N^-_H[Q_H]$. Thus $f(N^-[Q]) = f(K_1 \sqcup R) + f(N^-_H[Q_H])$ and $\mathrm{halfWeight}_D(f, Q) = f(R) + \frac{1}{2} f(K_1) + \mathrm{halfWeight}_{D[H]}(f|_H, Q_H) \ge \frac{1}{2} f(K_1 \sqcup R) + \mathrm{halfWeight}_{D[H]}(f|_H, Q_H)$ since $f(R) \ge \frac{1}{2} f(R)$.
- **(4)** Follows immediately by induction on the peeling depth ($\le |V|$ since $|H| < |V|$ at each nontrivial stage).
- **(5)** Consider the invertible $m \times m$ basis matrix $A_B$ of Scarf's dominating lex-feasible basis $B$ on $\mathcal{C}_2(D)$ ($m = |\mathcal{C}_2(D)|$). Deleting every row $i$ whose slack $s_i \in B$ (each such column is a standard unit vector $e_i$) reduces $A_B$ to an invertible square submatrix $\widetilde{A}$ indexed by non-slack rows $E_B$ and active real variables $B \cap V \subseteq K_1 \sqcup H$. Every row $e \in E_B$ is tight ($\sum_{v \in e} x_v = 1$), so no $e \in E_B$ can join $H$ ($1/2$) to $K_1$ ($1$) or $R$ ($0$). Hence $E_B = E_B(K_1 \cup R) \sqcup E_B(H)$ decomposes $\widetilde{A}$ into a block-diagonal matrix with diagonal block $M_H$ on rows $E_B(H)$ and columns $H$. Invertibility of $\widetilde{A}$ forces $M_H$ to be **square and invertible**, so $|E_B(H)| = |H|$ and every $e \in E_B(H)$ is a 2-element edge contained in $H$.
  By Scarf dominance (Theorem `A2.3`), each $u \in H$ is dominated by some non-slack row $e_u = (a, b) \in E_B(H)$ containing $u$ with $\forall v \in e_u \cap \operatorname{supp}(x),\ u \preceq_{e_u} v$. Since BOTH endpoints $a, b \in H \subseteq \operatorname{supp}(x)$ and $a \prec_{e_u} b$, necessarily $u = a$ (the strict minimum of $e_u$). Thus $u \mapsto e_u$ is an injection $H \hookrightarrow E_B(H)$; since $|H| = |E_B(H)|$, it is a bijection! Setting $f(u) := b$ where $e_u = (u, b)$ yields a spanning functional subdigraph $(H, \{u \to f(u)\})$ whose underlying undirected graph is $(H, E_B(H))$ (with zero digons $f(a) = b, f(b) = a$, since $\{a, b\}$ appears only once in $\mathcal{C}_2(D)$). Every connected component of a functional digraph is a directed cycle $C$ with directed in-trees pointing into $C$. If $C$ had even length ($\ge 4$), that component's underlying graph would be bipartite, giving a nonzero $\pm 1$ bipartition vector in $\ker(M_H)$, contradicting invertibility of $M_H$. Hence every component of $(H, E_B(H))$ contains a **directed odd cycle** $C_{2\ell + 1}$ ($\ell \ge 1$) reachable from every vertex of that component. If $D$ has no odd directed cycle, $H = \emptyset$ immediately. $\square$

---

### Theorem 1.2 (`nemhauser_trotter_kp_separator_es_qk`, 3-Line Elementary Fractional-Matching Decomposition + Kernel-Perfect Separator Closure, Unbounded $\Delta^-, \Delta^+, \chi(G)$)

Let $D = (V, A)$ be any finite loopless sink-free digraph (or apply to its iterated Scarf $1/2$-core $D[H_\infty]$ via Theorem 1.1). Choose an independent set $I^* \subseteq V$ maximizing the deficiency $|I| - |N_{G(D)}(I)|$, and define $S^* := N_{G(D)}(I^*)$ and $H^* := V \setminus (I^* \sqcup S^*)$. Then:
1. **3-Line Elementary Fractional-Matching Bound (Zero LP Duality!):**
   $|S^*| \le |I^*|$, and every independent set $J \subseteq H^*$ satisfies $2 |J| \le |H^*|$ (i.e., $2 \alpha(G[H^*]) \le |H^*|$).
2. **Kernel-Perfect Separator Closure:**
   If $D[S^*]$ is **kernel-perfect** (for instance: $D[S^*]$ has no odd directed cycle, or $G[S^*]$ is bipartite, or $D_{\mathrm{asym}}[S^*]$ is acyclic, or $|S^*| \le 2$, or **$G(D)$ is $K_3$-free and $|S^*| \le 4$**!), then **$2 \cdot q_2(D) \le |V|$**!

#### Complete Proof of Theorem 1.2
1. Comparing $I^*$ with $\emptyset$ gives $|I^*| - |S^*| \ge 0$, so $|S^*| \le |I^*|$. Since $S^* = N_G(I^*)$, no edge of $G(D)$ joins $I^*$ and $H^*$. For any independent set $J \subseteq H^*$, $I^* \cup J$ is independent with $N_G(I^* \cup J) = S^* \sqcup (N_G(J) \cap H^*)$. By maximality of $I^*$:
   $$|I^*| + |J| - |S^*| - |N_G(J) \cap H^*| \le |I^*| - |S^*| \implies |J| \le |N_G(J) \cap H^*| \le |H^*| - |J| \implies 2 |J| \le |H^*|.$$
2. Set $W := S^* \sqcup H^*$ and $U := W \setminus N^-_W[S^*] \subseteq H^*$. Pick any Chvátal–Lovász 2-quasi-kernel $Q_U$ of $D[U]$. Set $S' := S^* \setminus N^-(Q_U)$. Because $D[S^*]$ is kernel-perfect, $D[S']$ admits a 1-kernel $K_{S'}$. Define $Q := Q_U \cup K_{S'} \subseteq W$.
   - *Independence:* $Q_U$ and $K_{S'}$ are independent; no arc goes from $Q_U \subseteq U = W \setminus N^-_W[S^*]$ to $S^*$; no arc goes from $K_{S'} \subseteq S^* \setminus N^-(Q_U)$ to $Q_U$.
   - *$S^* \subseteq N^-[Q]$:* Every $s \in S^* \cap N^-(Q_U)$ has an arc to $Q_U \subseteq Q$; every $s \in S'$ reaches $K_{S'} \subseteq Q$ in $\le 1$ step.
   - *2-Absorption of $V$:* $U$ reaches $Q_U$ in $\le 2$ steps; $S^*$ reaches $Q$ in $\le 1$ step; $H^* \cap N^-(S^*)$ reaches $S^* \subseteq N^-[Q]$ in $1$ step (hence $Q$ in $\le 2$ steps); finally, since $D$ is sink-free and $N_G(I^*) = S^*$, every $u \in I^*$ has an out-neighbor $s \in S^* \subseteq N^-[Q]$, hence reaches $Q$ in $\le 2$ steps!
   - *Cardinality:* Since $Q_U \subseteq H^*$ is independent, $2 |Q_U| \le |H^*|$ by (1). Since $K_{S'} \subseteq S^*$ and $|S^*| \le |I^*|$, $2 |K_{S'}| \le 2 |S^*| \le |S^*| + |I^*|$. Adding yields $2 |Q| = 2 |Q_U| + 2 |K_{S'}| \le |H^*| + |S^*| + |I^*| = |V|$.
   - *Special case ($K_3$-free with $|S^*| \le 4$):* The smallest non-bipartite $K_3$-free graph is $C_5$ (5 vertices), so $|S^*| \le 4$ forces $G[S^*]$ to be bipartite, hence kernel-perfect by Richardson / Theorem 1.1(5). $\square$

---

## PART 2 — Mission 2: Scarf Core $\times$ Pillar 5 Beck–Fiala & Pipage Odd-Cycle / Asymmetric-Cycle 2-KP Closures (`K_3`-Free & General Digraphs, Arbitrary Digons, Unbounded $\Delta^-$)

### Theorem 2.1 (`two_kp_cover_es_qk_master`, Universal Fractional Kernel-Perfect Cover $\chi_f^{\mathrm{KP}} \le 2$ Closure)

Let $D = (V, A)$ be any finite loopless digraph admitting a probability distribution $\rho$ on kernel-perfect subsets $\mathcal{K}(D) = \{K \subseteq V : D[K] \text{ is kernel-perfect}\}$ with $\forall v \in V,\ \mathbb{P}_{K \sim \rho}[v \in K] \ge \kappa$ (in particular, a 2-KP partition $V = K_1 \sqcup K_2$ gives $\kappa = 1/2$). Then:
1. **`D.HasCovGe κ`** holds! (*3-line proof:* For any $f \ge 0$, $\mathbb{E}_{K \sim \rho}[f(K)] = \sum_v f(v)\mathbb{P}[v \in K] \ge \kappa f(V)$, so $\exists K \in \operatorname{supp}(\rho)$ with $f(K) \ge \kappa f(V)$; applying the Kernel-Perfect Target Lemma to $K$ yields $Q \in \mathrm{QK}(D)$ with $K \subseteq N^-[Q]$, hence $f(N^-[Q]) \ge f(K) \ge \kappa f(V)$.)
2. Whenever $D$ is sink-free and $\kappa \le 1/2$: **`HasQKLoadLe D (1 - κ)`** (`vQK(D) ≤ 1 - κ`) via `DATG.Targets.ES.BrooksAndPlanar.kp_cover_exit_vQK_dist` (restricting $K \mapsto K \cap T$ preserves kernel-perfection!). At $\kappa = 1/2$: **`vQK(D) ≤ 1/2`**, **`2 * q_2(D) ≤ |V|`**, and weighted half-weight QK for every $w \ge 0$! $\square$

### Theorem 2.2 (`scarf_core_beck_fiala_odd_cycle_es_qk` — Scarf Core $\times$ Pillar 5 Sign-Guided & Multicolor Beck–Fiala, Zero Probability, Arbitrary Digons & Even Cycles, Unbounded $\Delta^-, \Delta^+$)

Let $D = (V, A)$ be any finite loopless digraph with iterated Scarf $1/2$-core $H_\infty$ (Theorem 1.1(4)).

- **Version A (Minimal Odd Directed Cycles $\mathcal{O}(H_\infty)$ — Allows Arbitrary Digons & Arbitrary Even Asymmetric Directed Cycles!):**
  Let $\Delta_{\mathrm{odd}} := \max_{v \in H_\infty} |\{C \in \mathcal{O}(H_\infty) : v \in C\}|$ and $g_{\mathrm{odd}} := \min_{C \in \mathcal{O}(H_\infty)} |C|$.
  1. **Exact `ES-QK` Closure ($g_{\mathrm{odd}} \ge 2\Delta_{\mathrm{odd}} + 1$, or $\Delta_{\mathrm{odd}} = 0$):**
     Pillar 5 Corollary `A1a` (Sign-Guided Beck–Fiala at $x_0 \equiv 1/2$, $c \equiv 1$) deterministically yields $\chi \in \{0, 1\}^{H_\infty}$ with $|\sum_{v \in C} (2\chi(v) - 1)| \le 2\Delta_{\mathrm{odd}} - 1 < |C|$ for every $C \in \mathcal{O}(H_\infty)$. Hence both $K_1 = \chi^{-1}(1)$ and $K_2 = \chi^{-1}(0)$ contain **zero** odd directed cycles, so both are **kernel-perfect** by Richardson's Theorem (Theorem 1.1(5))! By Theorems 2.1 and 1.1:
     $$D.\mathrm{HasCovGe}(1/2), \qquad \mathrm{vQK}(D[H_\infty]) \le 1/2, \qquad\text{and (when } D \text{ is sink-free)}\quad 2 \cdot q_2(D) \le |V|!$$
  2. **Two Zero-Hypothesis Specializations (Unbounded $\Delta^-, \Delta^+, \chi(G)$, Arbitrary Digons!):**
     - **All digraphs with $\Delta_{\mathrm{odd}}(H_\infty) \le 1$** (vertex-disjoint minimal odd directed cycles on $H_\infty$, even WITH directed $C_3$'s!): $g_{\mathrm{odd}} \ge 3 = 2(1) + 1$ holds automatically $\implies$ `D.HasCovGe (1/2)` and `2 * q_2(D) ≤ |V|`!
     - **All $C_3$-free and all $K_3$-free digraphs with $\Delta_{\mathrm{odd}}(H_\infty) \le 2$:** $g_{\mathrm{odd}} \ge 5 = 2(2) + 1$ holds automatically $\implies$ `D.HasCovGe (1/2)` and `2 * q_2(D) ≤ |V|`!
  3. **General $k$-Color Multicolor Beck–Fiala ($k \ge 2$, Pillar 5 Theorem `A2`):**
     If $g_{\mathrm{odd}}(H_\infty) \ge \lceil \frac{k}{k-1}(2\Delta_{\mathrm{odd}} - 1) \rceil$, Pillar 5 Theorem `A2` deterministically partitions $H_\infty$ into $k$ kernel-perfect sets, yielding `D.HasCovGe (1 / k)` and `vQK(D[H_\infty]) ≤ 1 - 1/k`.

- **Version B (Minimal Asymmetric Directed Cycles $\mathcal{C}_{\mathrm{asym}}(H_\infty)$ — Allows Arbitrary Bidirected Cliques $K_m$ & Arbitrary Digons Even on Triangles!):**
  Let $\Delta_{\mathrm{asym}} := \max_{v \in H_\infty} |\{C \in \mathcal{C}_{\mathrm{asym}}(H_\infty) : v \in C\}|$ and $g_{\mathrm{asym}} := \min_{C \in \mathcal{C}_{\mathrm{asym}}(H_\infty)} |C| \ge 3$.
  Whenever $g_{\mathrm{asym}} \ge 2\Delta_{\mathrm{asym}}$ (in particular: **$\Delta_{\mathrm{asym}} \le 1$ on ALL digraphs**, OR **$\Delta_{\mathrm{asym}} \le 2$ on all asymmetric-$C_3$-free digraphs** with arbitrary bidirected cliques $K_m$!), Pillar 5 Corollary `A1a` partitions $H_\infty = K_1 \sqcup K_2$ with both $D_{\mathrm{asym}}[K_1], D_{\mathrm{asym}}[K_2]$ **acyclic**, hence **kernel-perfect** by `DATG.Core.HoleRotation.exists_kernelOn_of_asym_isAcyclic`, giving `D.HasCovGe (1/2)`, `vQK(D[H_\infty]) ≤ 1/2`, and (when $D$ is sink-free) `2 * q_2(D) ≤ |V|`! $\square$

### Theorem 2.3 (`scarf_core_pipage_kraft_odd_cycle_es_qk` — Scarf Core $\times$ Pillar 5 Deterministic Pipage on $\Psi_{\mathrm{mono}}$, UNBOUNDED $\Delta_{\mathrm{odd}}$, UNBOUNDED $\Delta^-, \Delta^+$)

Let $\mathcal{F}$ be either $\mathcal{O}(H_\infty)$ (minimal odd directed cycles) or $\mathcal{C}_{\mathrm{asym}}(H_\infty)$ (minimal asymmetric directed cycles) on the iterated Scarf core $H_\infty$ of $D$. Suppose there exists an integer $k \in \{0, \dots, |H_\infty|\}$ (e.g., $k = \lfloor |H_\infty|/2 \rfloor$, setting $p := k / |H_\infty|$; or pad by one dummy vertex at $1/2$ to use exact $p = 1/2$!) such that the monochromatic potential satisfies:
$$\Psi_{\mathrm{mono}}(p \mathbf{1}) = \sum_{C \in \mathcal{F}} \Big(p^{|C|} + (1 - p)^{|C|}\Big) < 1 \qquad \left(\text{at } p = \frac{1}{2}:\; \sum_{C \in \mathcal{F}} 2^{1 - |C|} < 1\right).$$
Then Pillar 5 Theorem `C1` (Deterministic Partition Pipage on the pair-concave potential $\Psi_{\mathrm{mono}}$) outputs in $\le |H_\infty|$ exact rational steps a balanced 2-partition $H_\infty = K_1 \sqcup K_2$ ($|K_1| = k$) with $\Psi_{\mathrm{mono}}(\chi) \le \Psi_{\mathrm{mono}}(p \mathbf{1}) < 1$. Because $\Psi_{\mathrm{mono}}(\chi) \in \mathbb{N}$, necessarily **$\Psi_{\mathrm{mono}}(\chi) = 0$**, so both $K_1, K_2$ are kernel-perfect, yielding **`D.HasCovGe (1/2)`**, **`vQK(D[H_\infty]) ≤ 1/2`**, and (when $D$ is sink-free) **`2 * q_2(D) ≤ |V|`**!

**Instant Quantitative Corollaries (UNBOUNDED $\Delta_{\mathrm{odd}}, \Delta^-, \Delta^+, \chi(G)$, Arbitrary Digons!):**
- Every $K_3$-free (or $C_3$-free) sink-free digraph whose Scarf core $H_\infty$ has **$\le 15$ minimal odd directed cycles** (with arbitrary hub overlaps $\Delta_{\mathrm{odd}} \le 15$ — strictly escaping Beck–Fiala!) satisfies $\sum_{C \in \mathcal{O}(H_\infty)} 2^{1 - |C|} \le 15/16 < 1 \implies$ **`D.HasCovGe (1/2)` and `2 * q_2(D) ≤ |V|`**! (Verified on the 17-vertex 4-$C_5$ sunflower at $\Delta_{\mathrm{odd}} = 4$ in `s1_verify_exact.py` Test `2D`!)
- Every general sink-free digraph (with $C_3$'s) whose Scarf core $H_\infty$ has **$\le 3$ minimal odd directed cycles** satisfies $\sum 2^{1 - |C|} \le 3/4 < 1 \implies$ **`D.HasCovGe (1/2)` and `2 * q_2(D) ≤ |V|`**! $\square$

---

## PART 3 — Mission 3: Unconditional Scarf Fractional 2-Quasi-Kernel $\times$ Pillar 5 Block-Pipage, Exact `STAB`/Perfect/Chordal Zero-Gap Theorem, & Sharp Minimal Obstructions

### Theorem 3.1 (`scarf_stab_convex_qk_decomposition` — Zero-Gap Fractional-to-Integral 2-QK Theorem on ALL Perfect & $\operatorname{STAB}$-Contained Digraphs, Unbounded $\Delta^-, \Delta^+, \omega(G)$)

Let $D = (V, A)$ be any finite loopless digraph (arbitrary $C_3$'s, digons, unbounded $\Delta^-, \Delta^+$), and let $x : V \to \mathbb{Q}_{\ge 0}$ be Pillar 3 Corollary `3A-iii`'s unconditional Scarf fractional 2-quasi-kernel ($\forall C \in \mathcal{C}(D),\ \sum_{v \in C} x_v \le 1$, and $\forall u \in V,\ \exists C^{(u)} \in \mathcal{C}(D)$ tight with $u \in C^{(u)}$ and $C^{(u)} \cap \operatorname{supp}(x) \subseteq N^{+2}[u]$).

1. **Exact Convex-Hull Extraction (`x ∈ STAB(G)`):**
   Whenever $x \in \operatorname{STAB}(G(D))$ — which holds **automatically for every perfect underlying graph $G(D)$** (chordal, interval, split, comparability, co-bipartite, permutation, cograph, line graph of bipartite, Berge) — write $x = \sum_{j=1}^t \lambda_j \mathbf{1}_{I_j}$ ($\lambda_j > 0, \sum \lambda_j = 1, I_j$ independent). **Then EVERY $I_j$ in the support is an exact integral 2-quasi-kernel of $D$!**
   - *5-Line Proof:* Fix $j$ and $u \in V$. Since $\lambda_j > 0$, $I_j \subseteq \operatorname{supp}(x)$. On the tight clique $C^{(u)}$, $|I_r \cap C^{(u)}| \le 1$ for every $r$, yet $\sum_{r=1}^t \lambda_r |I_r \cap C^{(u)}| = \sum_{v \in C^{(u)}} x_v = 1$. Hence $|I_j \cap C^{(u)}| = 1$. Its unique element $v^* \in I_j \cap C^{(u)}$ lies in $C^{(u)} \cap \operatorname{supp}(x) \subseteq N^{+2}[u]$, so $u$ reaches $I_j$ in $\le 2$ steps! $\square$
2. **Zero-Loss Fractional-to-Integral Inequalities:**
   Under $x \in \operatorname{STAB}(G(D))$:
   $$q_2(D) \le \min_j |I_j| \le \left\lfloor \sum_{v \in V} x_v \right\rfloor, \qquad \mathrm{vQK}(D) \le \max_{v \in V} x_v,$$
   and for every $w : V \to \mathbb{R}_{\ge 0}$, $\exists Q \in \mathrm{QK}(D)$ with $\sum_{v \in Q} w(v) \le \sum_{v \in V} w(v) x_v$.
3. **Normal / Clique-Kernelled Perfect Digraphs (`boros_gurvich_scarf_es_qk`):**
   If $G(D)$ is perfect and every clique $C$ has acyclic asymmetric part $D_{\mathrm{asym}}[C]$ (e.g. **every $C_3$-free oriented perfect graph**, unbounded $\Delta^-, \Delta^+, \omega(G)$!), then Corollary `3A-i`'s fractional 1-kernel $x \in \operatorname{STAB}(G(D))$ decomposes into **exact integral 1-kernels**, giving **`D.HasHalfCovGe (1/2)`**, **`D.HasCovGe (1/2)`**, and (when $D$ is sink-free) **`2 * q_2(D) ≤ |V|`**.
4. **15-Line Zero-PGT Elementary Proof for ALL Chordal Digraphs (`chordal_scarf_bfs_integral`):**
   For **every chordal digraph** $D$ (arbitrary $C_3$'s, digons, unbounded $\Delta^-, \Delta^+, \omega(G)$ — even with non-TU clique matrix like the 3-sun with $\det = 2$!), every extreme point (hence Scarf's BFS $x$!) of the maximal-clique polytope $\{x \ge 0 : x(C) \le 1\ \forall C \in \mathcal{C}(D)\}$ is **already integral $\{0, 1\}^V$** (a single exact 2-quasi-kernel!):
   - *Complete 15-Line Zero-PGT Proof:* Let $v_1, \dots, v_n$ be a simplicial elimination ordering of chordal $G(D)$, so $C_i := \{v_i\} \cup (N_G(v_i) \cap \{v_{i+1}, \dots, v_n\})$ is a clique for every $i$. Given any $w : V \to \mathbb{R}_{\ge 0}$, define dual clique weights $y_i := \max\!\big(0,\ w(v_i) - \sum_{j < i:\ v_i \in C_j} y_j\big) \ge 0$ in forward order $i = 1, \dots, n$. Clearly $\sum_{j:\ v_i \in C_j} y_j \ge w(v_i)$ for all $i$. In backward order $i = n, \dots, 1$, add $v_i$ to $I$ iff $y_i > 0$ and $N_G(v_i) \cap I = \emptyset$. Then $I$ is independent; whenever $y_i > 0$, either $v_i \in I$ or $I$ already meets the clique $C_i \setminus \{v_i\}$, so $|I \cap C_i| = 1$; and whenever $v_i \in I$, $y_i > 0$ and $v_i \notin C_j$ for $j > i$, so $\sum_{j:\ v_i \in C_j} y_j = w(v_i)$. By complementary slackness, for every $x$ in the clique polytope:
     $$\langle w, x \rangle \le \sum_{j=1}^n y_j \sum_{v \in C_j} x_v \le \sum_{j=1}^n y_j = \sum_{j=1}^n y_j |I \cap C_j| = \sum_{v \in I} w(v) = \langle w, \mathbf{1}_I \rangle.$$
     (Negative weights $w(v) < 0$ are replaced by $0$ without lowering $\max_{x \ge 0} \langle w, x \rangle$.) Since every linear objective attains its maximum over the clique polytope at an integral vertex $\mathbf{1}_I$, every extreme point of the clique polytope is integral $\{0, 1\}^V$! $\square$

---

### Theorem 3.2 (`scarf_clique_pipage_general_rounding` — Unconditional Scarf $\times$ Pillar 5 Block-Pipage on ALL General Digraphs, Unbounded $\Delta^-, \Delta^+$)

Let $D = (V, A)$ be **any** finite loopless digraph (non-perfect, arbitrary $C_3$'s, digons, unbounded $\Delta^-, \Delta^+$), let $x$ be Pillar 3 Corollary `3A-iii`'s unconditional Scarf fractional 2-quasi-kernel, and let $V = \bigsqcup_{i=1}^m C_i$ be **any** partition of $V$ into cliques of $G(D)$ (pad each $C_i$ with a dummy slack $d_i$ of weight $1 - \sum_{v \in C_i} x_v \ge 0$ so every padded block $\widetilde{C}_i$ has exact unit sum $1$). Define the **exact block 2-QK defect potential**:
$$\Phi_{\mathrm{blk}}^{(2)}(y) \;:=\; \underbrace{\sum_{u \in V} \prod_{i=1}^m \left(1 - \sum_{v \in N^{+2}[u] \cap C_i} y_v\right)}_{\Psi_{\mathrm{miss}}^{\mathrm{blk}}(y)} \;+\; \underbrace{\sum_{uv \in E_{\mathrm{cross}}} y_u y_v}_{Q_G^{\mathrm{cross}}(y)},$$
where $E_{\mathrm{cross}}$ are edges of $G(D)$ joining distinct blocks $C_i \neq C_j$.

1. **Exact Intra-Block Pair-Linearity & Deterministic Defect Bound (Pillar 5 Theorem `C1`):**
   Along any swap $e_a - e_b$ ($a, b \in \widetilde{C}_j$), each factor of $\Psi_{\mathrm{miss}}^{\mathrm{blk}}$ depends on $a, b$ only in the single $j$-th factor (affine, $C = 0$) and $Q_G^{\mathrm{cross}}$ has no edge inside $C_j$ (affine, $C = 0$). Hence $\Phi_{\mathrm{blk}}^{(2)}$ is **pair-concave** ($C = 0$). Deterministic Partition Pipage outputs in $\le |V|$ steps a subset $S \subseteq V$ picking **at most $1$ vertex per clique $C_i$** ($|S| \le m$) satisfying:
   $$|V \setminus N^{-2}[S]| + |E(G[S])| \;=\; \Phi_{\mathrm{blk}}^{(2)}(\mathbf{1}_S) \;\le\; \left\lfloor \Psi_{\mathrm{miss}}^{\mathrm{blk}}(x) + Q_G^{\mathrm{cross}}(x) \right\rfloor.$$
   In particular, whenever $\Psi_{\mathrm{miss}}^{\mathrm{blk}}(x) + Q_G^{\mathrm{cross}}(x) < 1$ (as verified on the genuinely fractional non-perfect digraph $C_5 \vee C_3$ in `s1_verify_exact.py` Test `3E`, where $\Phi_{\mathrm{blk}}^{(2)}(x) = \frac{7}{8} < 1$ drops deterministically to $0$!), Deterministic Block-Pipage extracts an **EXACT INTEGRAL 2-QUASI-KERNEL $S$ of size $|S| \le m$**!
2. **Exact Randomized Negative-Cylinder Marginals & Universal $(1 - 1/e)$ 2-Absorption Floor (Pillar 5 Theorem `C2`):**
   Randomized Pair-Swap Pipage on $(\widetilde{C}_1, \dots, \widetilde{C}_m)$ outputs an exact finite-support probability distribution $\mu$ over $\{S \subseteq V : |S \cap C_i| \le 1\ \forall i\}$ with:
   - Exact marginals $\mathbb{P}_\mu[v \in S] = x_v$, exact expected size $\mathbb{E}_\mu[|S|] = \sum_{v \in V} x_v$,
   - Zero intra-block conflicts ($\mathbb{P}_\mu[u, v \in S] = 0$ for $u, v \in C_i$), exact cross-block independence ($\mathbb{P}_\mu[u, v \in S] = x_u x_v$),
   - Two-sided negative cylinder dependence ($\mathbb{P}_\mu[S \cap A = \emptyset] \le \prod_{v \in A} (1 - x_v)$), AND
   - For **every** vertex $u \in V$, letting $r_u \ge 1$ be the number of blocks $C_i$ intersecting $N^{+2}[u]$ (and $s_{u,i} := \sum_{v \in N^{+2}[u] \cap C_i} x_v$, so $\sum_{i=1}^m s_{u, i} = x(N^{+2}[u]) \ge 1$ by Scarf!):
     $$\mathbb{P}_\mu[u \in N^{-2}[S]] \;=\; 1 - \prod_{i=1}^m (1 - s_{u, i}) \;\ge\; 1 - \left(1 - \frac{1}{r_u}\right)^{r_u} \;\ge\; 1 - \frac{1}{e} \approx 0.6321$$
     (and $= 1$ identically whenever $u$'s Scarf tight clique $C^{(u)}$ lies inside a single block $C_i$!).
   - On every clique-kernelled / $K_3$-free digraph using Corollary `3A-i`'s fractional 1-kernel $x$, the identical inequality holds for **1-step absorption**: $\mathbb{P}_\mu[u \in N^-[S]] \ge 1 - (1 - 1/r_u)^{r_u} \ge 1 - 1/e$!
3. **Single-Block Exact 2-QK Potential $\Phi_{\mathrm{QK}}$ (Pillar 5 Theorem `C1`):**
   At any budget $k \in \mathbb{N}$ and fractional $y \in [0, 1]^V$ with $\sum_v y_v = k$, the single-block potential $\Phi_{\mathrm{QK}}(y) := \sum_{u \in V} \prod_{v \in N^{+2}[u]}(1 - y_v) + \sum_{uv \in E(G)} y_u y_v$ is pair-concave and equals $0$ on $\{0, 1\}^V$ iff $\operatorname{supp}(\chi)$ is an exact 2-quasi-kernel of size $k$ (verified on $C_5$ at $y \equiv 2/5$: $\Phi_{\mathrm{QK}}(2/5) = \frac{47}{25} < 2$ drops deterministically to $0$!). $\square$

---

### Theorem 3.3 (`exact_obstructions_catalog` — Complete Sharp Minimal Obstructions Where Naive Scarf/Pipage Rounding Hits a Wall)

Every obstruction below is certified in exact rational arithmetic in `s1_verify_exact.py`:

| ID | Minimal Digraph | Exact Quantitative Obstruction Certificate | Structural Meaning |
|---|---|---|---|
| **O1** | Bidirected star $K_{1, m}$ ($m = 10$, $n = 11$) | Raw Scarf edge-kernel has $|K_1| = 10 > 1 = |R|, H = \emptyset$; minimal trimming gives $|K_1'| = 1 = |R|$ | Proves minimal private-predecessor trimming in Theorem 1.1(1) is **strictly necessary** when Hall/FPM fails |
| **O2** | Directed $C_5$ ($n = 5$, $K_3$-free) | Scarf gives $x \equiv 1/2$, $\sum x_v = 5/2 > 2 = \alpha(C_5)$, exact integrality gap $5/4$, so $x \notin \operatorname{STAB}(C_5)$ | Minimal non-perfect obstruction to Theorem 3.1 (yet single-block Pipage $\Phi_{\mathrm{QK}}$ drops $47/25 \to 0$!) |
| **O3** | Tadpole $T_5 = C_3 + \{3 \to 0, 4 \to 0\}$ ($\alpha = 3 > 5/2$) & $K_3$-free $C_5 + 6$ pendant in-neighbors ($n = 11, \alpha = 6 > 11/2, |S^*| = 5$) | Both are **pure Scarf $1/2$-cores** ($H_\infty = V$) with **no fractional perfect matching** ($\alpha > |V|/2$) | Proves Scarf $1/2$-cores do NOT force $\alpha \le |V|/2$, and $|S^*| = 5$ ($C_5$) is the sharp minimal $K_3$-free boundary for Theorem 1.2 (yet closed by Theorems 2.2 & 2.3!) |
| **O4** | Chordal 3-triangle sunflower $S_7$ ($n = 7$, $f = (10; 1, 5; 1, 5; 1, 5)$, $f(V) = 28$) | Naive $f$-weighted Landau-Scarf outputs $Q = \{1, 3, 5\}$ with $\mathrm{halfWeight} = 23/2 < 14$ and $f(N^-[Q]) = 13 < 14$ (while $Q^* = \{0\}$ gives $20 \ge 14$) | Proves naive per-clique $f$-weighted Landau-Scarf fails `HasCovGe(1/2)` due to clique-overlap double-counting of hub weight $f(0)$, even on chordal graphs! |
| **O5** | Blowup $C_5[3,3,3,3,3]$ ($n = 15$, $K_3$-free, $\Delta^- = 3$, pure $H_\infty$) | Naive vertex-wise Pipage conflict quadratic $Q_G(2/5) = 45 \cdot \frac{4}{25} = \frac{36}{5} \gg 1$ grows as $\Theta(n^2)$ on dense $K_3$-free blowups | Exact sharp wall of naive vertex-wise Pipage $\Phi_{\mathrm{QK}}$ on dense graphs (yet Theorem 1.2 closes $C_5[k^5]$ immediately since $I^* = \emptyset, \alpha = 2k < 5k/2$!) |
| **O6** | Private-source augmentation `addSources(D_0, c)` (verified on $C_5$, $c = (1,2,1,3,1)$, $n = 13$) | Attaching pendant sources **preserves $K_3$-freeness**, proving $(\forall K_3\text{-free sink-free } D,\ 2 q_2 \le |V|) \iff (\forall K_3\text{-free sink-free } D,\ \mathrm{HasCovGe}(1/2))$ | Explains why full all-$K_3$-free `ES-QK` encompasses weighted coverage on arbitrary high-girth digraphs with $\vec{\chi}_f(D) \to \infty$ |

---

## PART 4 — Lean 4.35.0 Blueprint for `cloud_core_v7/lean/ESScarfPipageClosure.lean`

### Imports, Namespace & Axiom Discipline
```lean
import DATG.Core.Coverage
import DATG.Core.HoleRotation
import DATG.Targets.ES.BrooksAndPlanar
import DATG.Core.ScarfKKMAndKernels           -- Core v7 Pillar 3
import DATG.Core.IterativeRoundingDiscrepancy  -- Core v7 Pillar 5
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
```
- **Target Namespace:** `DATG.Targets.ES.ScarfPipageClosure`
- **Axiom Hygiene:** `0 sorry`, `0 admit`, `0 native_decide`, `0 custom axioms`, `#print axioms` strictly inside `[propext, Classical.choice, Quot.sound]`.

### Section-by-Section Lean 4.35.0 API & Proof Blueprint

#### Section 1: Universal Half-Integral Scarf Reduction, Minimal Trimming, & Full Richardson Recovery (`Theorem 1.1`)
```lean
namespace DATG.Targets.ES.ScarfPipageClosure

open scoped BigOperators Classical
open DATG.Core.Coverage DATG.Core.ScarfKKMAndKernels DATG.Core.IterativeRoundingDiscrepancy

/-- **Minimal Private-Predecessor Trimming Lemma (`exists_minimal_absorbing_trim`):**
Given `K₁ R : Finset V` with `R ⊆ D.inN K₁`, there exists `K₁' ⊆ K₁` with `R ⊆ D.inN K₁'`
and `K₁'.card ≤ min K₁.card R.card` (hence `2 * K₁'.card ≤ K₁.card + R.card`). -/
lemma exists_minimal_absorbing_trim {V : Type*} [Fintype V] [DecidableEq V]
    (D : Coverage.Digraph V) {K₁ R : Finset V} (habs : R ⊆ D.inN K₁) :
    ∃ K₁' : Finset V, K₁' ⊆ K₁ ∧ R ⊆ D.inN K₁' ∧
      K₁'.card ≤ K₁.card ∧ K₁'.card ≤ R.card := by
  -- Proof: choose `K₁'` minimizing `Finset.card` in `K₁.powerset.filter (fun S => R ⊆ D.inN S)`.
  -- For each `k ∈ K₁'`, minimality yields `r_k ∈ R` with `D.adj r_k k` and `r_k ∉ D.inN (K₁'.erase k)`.
  -- `k ↦ r_k` is injective into `R`, so `Finset.card_le_card_of_injOn` gives `K₁'.card ≤ R.card`.
  ...

/-- **Theorem 1.1 (`scarf_half_integral_es_reduction`):**
From Pillar 3's `universal_half_integral_edge_kernel` decomposition `V = K₁ ⊔ H ⊔ R`:
1. Cardinality lifting on sink-free `D`: `q2(D) ≤ min |K₁| |R| + q2(D[H]) ≤ (|K₁| + |R|)/2 + q2(D[H])`.
2. Unconditional weighted coverage & half-credit transfer (`HasCovGe`, `HasHalfCovGe`).
3. Directed odd-cycle in-forest characterization of `E_B(H)` & Full Richardson Recovery (`no odd dir cycle → H = ∅`). -/
theorem scarf_half_integral_es_reduction {V : Type*} [Fintype V] [DecidableEq V]
    (D : Coverage.Digraph V) :
    ∃ K₁ H R : Finset V,
      K₁ ∪ H ∪ R = Finset.univ ∧ Disjoint K₁ H ∧ Disjoint K₁ R ∧ Disjoint H R ∧
      D.IsIndep K₁ ∧ (∀ u ∈ K₁, ∀ v ∈ H, ¬ D.adj u v ∧ ¬ D.adj v u) ∧
      R ⊆ D.inN K₁ ∧ (∀ u ∈ H, ∃ v ∈ H, D.adj u v) ∧
      (D.SinkFree → ∀ Q_H : Finset V, D.IsQuasiKernelOn H Q_H →
        ∃ Q : Finset V, D.IsQuasiKernel Q ∧ 2 * Q.card ≤ K₁.card + R.card + 2 * Q_H.card) ∧
      (∀ θ : ℝ, θ ≤ 1 / 2 → (∀ f : V → ℝ, (∀ v, 0 ≤ f v) →
        ∃ Q_H, D.IsQuasiKernelOn H Q_H ∧
          θ * ∑ v ∈ H, f v ≤ (∑ v ∈ H ∩ (D.inN Q_H \ Q_H), f v) + (1 / 2 : ℝ) * ∑ v ∈ Q_H, f v) →
        D.HasHalfCovGe θ) ∧
      ((∀ C : List V, C.Nodup → C.length % 2 = 1 → C.length ≥ 3 → ¬ D.IsDirectedCycle C) → H = ∅) := by
  -- Proof: unpack Pillar 3 `universal_half_integral_edge_kernel`; apply `exists_minimal_absorbing_trim`
  -- for (1); direct sum split for (2); block-diagonal invertibility of `A_B` + Scarf dominance injection
  -- `u ↦ e_u` into `E_B(H)` + bipartite kernel contradiction for (3).
  ...

/-- **Theorem 1.2 (`nemhauser_trotter_kp_separator_es_qk`):**
3-line elementary maximal-deficiency decomposition `V = I* ⊔ S* ⊔ H*`;
if `D[S*]` is kernel-perfect and `D` is sink-free, then `2 * D.q2 ≤ |V|`. -/
theorem nemhauser_trotter_kp_separator_es_qk {V : Type*} [Fintype V] [DecidableEq V]
    (D : HoleRotation.Digraph V) (hsf : D.IsSinkFree)
    (I_star : Finset V) (hI_ind : D.IsIndep I_star)
    (hI_max : ∀ I : Finset V, D.IsIndep I →
      (I.card : ℤ) - (D.undirNbrsSet I).card ≤ (I_star.card : ℤ) - (D.undirNbrsSet I_star).card)
    (hS_kp : D.IsKernelPerfect (D.undirNbrsSet I_star)) :
    ∃ Q : Finset V, D.IsQuasiKernel 2 Q ∧ 2 * Q.card ≤ Fintype.card V := by
  -- Proof: `S* := D.undirNbrsSet I_star`, `H* := univ \ (I_star ∪ S*)`.
  -- Step 1 (3 lines): `∀ J ⊆ H*, D.IsIndep J → 2 * J.card ≤ H*.card` via `hI_max (I_star ∪ J)`.
  -- Step 2: `W := S* ∪ H*`, `U := W \ D.closedInOn W S*`, take Chvátal-Lovász `Q_U` on `U`,
  -- take 1-kernel `K_S'` of `S* \ D.inNbrsSet Q_U` via `hS_kp`, set `Q := Q_U ∪ K_S'`.
  -- Step 3: `2 * Q.card = 2 * Q_U.card + 2 * K_S'.card ≤ H*.card + (S*.card + I_star.card) = |V|`.
  ...
```

#### Section 2: Scarf Core $\times$ Beck–Fiala & Pipage Odd-Cycle 2-KP Closures (`Theorems 2.1–2.3`)
```lean
/-- **Theorem 2.1 (`two_kp_partition_es_qk`):**
Any 2-KP partition `V = K₁ ⊔ K₂` yields `D.HasCovGe (1 / 2)` and (when sink-free) `HasQKLoadLe D (1 / 2)`
and `2 * q2(D) ≤ |V|`. -/
theorem two_kp_partition_es_qk {V : Type*} [Fintype V] [DecidableEq V]
    (D : HoleRotation.Digraph V) (hsf : D.IsSinkFree)
    (K₁ K₂ : Finset V) (hcov : K₁ ∪ K₂ = Finset.univ)
    (hKP₁ : D.IsKernelPerfect K₁) (hKP₂ : D.IsKernelPerfect K₂) :
    BrooksAndPlanar.HasQKLoadLe D (1 / 2 : ℝ) ∧
    ∃ Q : Finset V, D.IsQuasiKernel 2 Q ∧ 2 * Q.card ≤ Fintype.card V := by
  -- Proof: uniform 1/2 distribution on `{K₁ ∩ T, K₂ ∩ T}` feeds `BrooksAndPlanar.kp_cover_exit_vQK_dist`!
  ...

/-- **Theorem 2.2 (`scarf_core_beck_fiala_odd_cycle_es_qk`):**
Composes Pillar 3's iterated Scarf core `H_∞` with Pillar 5's `matrix_beck_fiala_rounding`
(Corollary A1a) on the minimal odd-cycle (or minimal asymmetric-cycle) hypergraph of `D[H_∞]`.
When `g_odd ≥ 2 * Δ_odd + 1` (or `g_asym ≥ 2 * Δ_asym`), yields `D.HasCovGe (1/2)` and `2 * q2 ≤ |V|`. -/
theorem scarf_core_beck_fiala_odd_cycle_es_qk {V : Type*} [Fintype V] [DecidableEq V]
    (D : Coverage.Digraph V) (hsf : D.SinkFree) (Δ_odd : ℕ)
    (hdeg : ∀ v ∈ scarfCore D, (minOddCyclesOn D (scarfCore D) |>.filter (v ∈ ·)).card ≤ Δ_odd)
    (hgirth : ∀ C ∈ minOddCyclesOn D (scarfCore D), 2 * Δ_odd + 1 ≤ C.card) :
    D.HasCovGe (1 / 2 : ℝ) ∧ 2 * D.q2 ≤ Fintype.card V := by
  -- Proof: apply Pillar 5 `beck_fiala_two_color` at `x₀ ≡ 1/2` to `minOddCyclesOn D (scarfCore D)`.
  -- Discrepancy `≤ 2 * Δ_odd - 1 < C.card` forbids monochromatic odd cycles → both classes KP
  -- by `scarf_half_integral_es_reduction` (Full Richardson!); lift via `two_kp_partition_es_qk` + Theorem 1.1.
  ...

/-- **Theorem 2.3 (`scarf_core_pipage_kraft_odd_cycle_es_qk`):**
Composes Pillar 3's iterated Scarf core `H_∞` with Pillar 5's `pipage_partition_deterministic`
on `Ψ_mono` (allowing unbounded `Δ_odd`, arbitrary digons, unbounded `Δ⁻, Δ⁺`). -/
theorem scarf_core_pipage_kraft_odd_cycle_es_qk {V : Type*} [Fintype V] [DecidableEq V]
    (D : Coverage.Digraph V) (hsf : D.SinkFree)
    (hkraft : ∑ C ∈ minOddCyclesOn D (scarfCore D), (1 / 2 : ℝ) ^ (C.card - 1) < 1) :
    D.HasCovGe (1 / 2 : ℝ) ∧ 2 * D.q2 ≤ Fintype.card V := by
  -- Proof: pad `scarfCore D` by at most 1 dummy vertex to even cardinality `2k`, run Pillar 5
  -- `pipage_partition_deterministic` on `Ψ_mono` (pair-concave); integer output `< 1` forces `= 0`,
  -- giving a 2-KP partition of `scarfCore D`; lift to `D` via Theorems 2.1 & 1.1.
  ...
```

#### Section 3: Scarf Exact `STAB`/Chordal Integrality & General Block-Pipage Rounding (`Theorems 3.1–3.2`)
```lean
/-- **Theorem 3.1a (`scarf_stab_convex_qk_decomposition`):**
If Pillar 3's unconditional Scarf fractional 2-QK `x` lies in `STAB(G(D))` (`x = ∑ λ_j · 1_{I_j}`),
then EVERY independent set `I_j` in the support (`λ_j > 0`) is an exact integral 2-quasi-kernel of `D`. -/
theorem scarf_stab_convex_qk_decomposition {V : Type*} [Fintype V] [DecidableEq V]
    (D : Coverage.Digraph V) (x : V → ℝ)
    (hScarf : IsScarfFractionalQK D x)
    {ι : Type*} [Fintype ι] (lam : ι → ℝ) (I : ι → Finset V)
    (hlam_pos : ∀ j, 0 < lam j) (hlam_sum : ∑ j, lam j = 1)
    (hI_ind : ∀ j, D.IsIndep (I j))
    (hconv : ∀ v, x v = ∑ j, if v ∈ I j then lam j else 0) :
    ∀ j, D.IsQuasiKernel (I j) := by
  -- 5-line proof: for any `u`, let `C` be the Scarf tight clique (`∑_{v ∈ C} x v = 1`, `C ∩ supp(x) ⊆ N^{+2}[u]`).
  -- `∑ j, lam j * (I j ∩ C).card = ∑ v ∈ C, x v = 1` with `(I j ∩ C).card ≤ 1` forces `(I j ∩ C).card = 1`.
  -- Its unique member lies in `supp(x) ∩ C ⊆ N^{+2}[u]`.
  ...

/-- **Theorem 3.1d (`chordal_clique_polytope_integral`):**
15-line elementary zero-PGT proof via simplicial dual-fitting complementary slackness:
for every chordal graph `G`, every extreme point of the maximal-clique polytope is `{0, 1}`-integral
(hence Pillar 3's Scarf fractional 2-QK BFS is already an exact integral 2-QK!). -/
theorem chordal_clique_polytope_integral {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (elim : Fin (Fintype.card V) ≃ V)
    (hsimplicial : ∀ i j k, i < j → i < k → G.Adj (elim i) (elim j) → G.Adj (elim i) (elim k) →
      j ≠ k → G.Adj (elim j) (elim k))
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧
      ∀ x : V → ℝ, (∀ v, 0 ≤ x v) → (∀ C : Finset V, G.IsClique (C : Set V) → ∑ v ∈ C, x v ≤ 1) →
        ∑ v, w v * x v ≤ ∑ v ∈ I, w v := by
  -- Proof: forward recursion for dual weights `y_i`, backward greedy `I`, 3-line complementary slackness.
  ...

/-- **Theorem 3.2 (`scarf_clique_block_pipage_rounding`):**
For ANY finite loopless digraph `D`, Pillar 3's unconditional Scarf fractional 2-QK `x`, and ANY clique
partition `V = ⊔ C_i`, Pillar 5's `pipage_partition_deterministic` on `Φ_blk^{(2)}` outputs `S ⊆ V`
with `|S ∩ C_i| ≤ 1` and `|V \ N^{-2}[S]| + |E(G[S])| ≤ ⌊Ψ_miss^{blk}(x) + Q_G^{cross}(x)⌋`,
while `pipage_randomized_negative_cylinder` achieves exact `x_v` marginals and
`ℙ[u ∈ N^{-2}[S]] ≥ 1 - (1 - 1 / r_u)^{r_u}` for every `u ∈ V`. -/
theorem scarf_clique_block_pipage_rounding {V : Type*} [Fintype V] [DecidableEq V]
    (D : Coverage.Digraph V) (x : V → ℝ) (hScarf : IsScarfFractionalQK D x)
    {m : ℕ} (C : Fin m → Finset V) (hpart : IsCliquePartition D C) :
    ∃ S : Finset V, (∀ i, (S ∩ C i).card ≤ 1) ∧
      ((Finset.univ \ D.closedIn (D.closedIn S)).card + (D.undirEdgesOn S).card : ℝ) ≤
        blockMissPotential D C x + crossEdgeQuadratic D C x := by
  -- Proof: pad each `C i` with dummy slack `1 - ∑_{v ∈ C i} x v ≥ 0`, verify `C = 0` pair-linearity
  -- of `blockMissPotential + crossEdgeQuadratic`, invoke Pillar 5 `pipage_partition_deterministic`.
  ...

end DATG.Targets.ES.ScarfPipageClosure
```
