# DATG Core v7 — Pillar 5: Iterative LP Rounding, Beck–Fiala Discrepancy, Negatively-Correlated Pipage Rounding, & Depth-`L` Hypergraph Augmentation

**Architect:** `P5-ROUND-DISC`
**Target Core Module Blueprint:** `cloud_core_v7/lean/IterativeRoundingDiscrepancy.lean` (namespace `DATG.Core.IterativeRoundingDiscrepancy`)
**Exact Zero-Float Verifier:** `cloud_core_v7/scripts/p5_verify_exact.py` (audited via `tools/audit_zero_float.py`: `AST PASS` & `RUN PASS`, 0 floats, 0 `/`, stdlib-only, 0 warnings, 0 `__pycache__`)

---

## 0. Architectural Positioning & Non-Duplication Map

Pillar 5 fills four completely absent deterministic/structural rounding & augmentation engines in `DATG/Core/`:

| Existing `DATG/Core/` Module | What It Already Provides | What Pillar 5 Adds (Zero Duplication) |
|---|---|---|
| `EntropicLLL.lean`, `RepairSampling.lean`, `AbsorbingNibble.lean` | Probabilistic / entropic resampling and dense nibbles | **Zero-probability** linear-algebraic Beck–Fiala (`< Δ` and multicolor `< 2Δ - 1`) + **negatively-correlated** deterministic/randomized pipage rounding |
| `TotalUnimodularity.lean`, `LucchesiYounger.lean` | TU matrices, cross-free uncrossing (`exists_crossFree_span_basis`), `IsLaminar`, integral polyhedra | **Non-TU** Lau–Ravi–Singh iterative LP rounding: basic-solution sparsity, sharp laminar bound `2|V| - 1`, 5-line Jain `1/2`-theorem, 8-line Singh–Lau `+1` and `r`-uniform `+(r-1)` iterative constraint dropping |
| `BlossomMatching.lean`, `OrientedPackingDrops.lean`, `HypergraphTransversals.lean` | 2-uniform augmenting paths, depth-2 oriented triangle drops, Haxell bipartite hypergraph matchability | **General all-`r` ($r \ge 3$), all-depth `L` ($p = L + 1 \ge 1$)** Hurkens–Schrijver hypergraph augmentation & packing ratio theorem via BFS distance-layer dual weights |

Cross-target bridges reach **all five** active target pillars: **`Tuza`**, **`Woodall`**, **`ES`**, **`NL`**, and **`BT`**.

---

## Part A — Beck–Fiala Linear-Algebraic Discrepancy & Multicolor Rounding (`NL`, `ES`, `Woodall`, `Tuza`)

### Theorem A1 (Sign-Guided Column-Sparse Matrix Beck–Fiala Rounding)
Let $V$ and $I$ be finite types, let $A : I \to V \to \mathbb{R}$ have maximum column support size at most $\Delta \in \mathbb{N}$:
$$\forall v \in V,\qquad |\{i \in I : A(i, v) \ne 0\}| \le \Delta,$$
let $x_0 : V \to \mathbb{R}$ satisfy $0 \le x_0(v) \le 1$ for all $v \in V$, and let $c : V \to \mathbb{R}$ be any linear cost vector. Then there exists an integral vector $\chi : V \to \mathbb{R}$ with $\chi(v) \in \{0, 1\}$ for all $v \in V$ such that:
1. **Zero-loss linear objective:** $\sum_{v \in V} c(v) \chi(v) \le \sum_{v \in V} c(v) x_0(v)$, and
2. **Strict additive discrepancy:** for every $i \in I$, setting $M_i = \max_{v \in V} |A(i, v)|$:
   - if $\Delta = 0$ (or $\{v : A(i, v) \ne 0 \land 0 < x_0(v) < 1\} = \emptyset$), then $\sum_{v} A(i, v)(\chi(v) - x_0(v)) = 0$;
   - if $\Delta \ge 1$ and $M_i > 0$, then
     $$\left|\sum_{v \in V} A(i, v)\big(\chi(v) - x_0(v)\big)\right| < \Delta \cdot M_i.$$

#### Complete Proof
Induct strongly on $|F(x)|$ where $F(x) = \{v \in V : 0 < x(v) < 1\}$ is the set of floating variables.
We prove the stronger inductive invariant: for every $x \in [0, 1]^V$, there exists $\chi \in \{0, 1\}^V$ such that:
- (i) $\chi(v) = x(v)$ for all $v \notin F(x)$ (frozen variables never move),
- (ii) $\sum_{v \in V} c(v) \chi(v) \le \sum_{v \in V} c(v) x(v)$, and
- (iii) for every $i \in I$, letting $S_i(x) = \{v \in F(x) : A(i, v) \ne 0\}$:
  - if $|S_i(x)| = 0$, then $\sum_v A(i, v)(\chi(v) - x(v)) = 0$;
  - if $|S_i(x)| \ge 1$, then $\left|\sum_v A(i, v)(\chi(v) - x(v))\right| < \min(|S_i(x)|, \Delta) \cdot M_i$ (note $|S_i(x)| \ge 1$ forces $\Delta \ge 1$ and $M_i > 0$).

**Base case ($F(x) = \emptyset$):** Set $\chi = x$. Every $S_i(x) = \emptyset$, so (i)–(iii) hold trivially.

**Inductive step ($F(x) \ne \emptyset$):**
Let $B(x) = \{i \in I : |S_i(x)| > \Delta\}$ be the set of active ("big") rows.
Double-counting nonzero incidences $(i, v) \in B(x) \times F(x)$ with $A(i, v) \ne 0$:
$$(\Delta + 1)\,|B(x)| \le \sum_{i \in B(x)} |S_i(x)| = \sum_{v \in F(x)} |\{i \in B(x) : A(i, v) \ne 0\}| \le \Delta\,|F(x)| < (\Delta + 1)\,|F(x)|,$$
where the final strict inequality uses $|F(x)| \ge 1$. Dividing by $\Delta + 1 > 0$ gives $|B(x)| < |F(x)|$.

Consider the $\mathbb{R}$-linear map $T : (F(x) \to \mathbb{R}) \to (B(x) \to \mathbb{R})$ given by $(T d)(i) = \sum_{v \in F(x)} A(i, v) d(v)$.
By finite-dimensional rank-nullity:
$$\operatorname{finrank}(\ker T) + \operatorname{finrank}(\operatorname{range} T) = |F(x)|, \qquad \operatorname{finrank}(\operatorname{range} T) \le |B(x)| < |F(x)|,$$
so $\operatorname{finrank}(\ker T) \ge 1$ and there exists $d_0 \in \ker T$ with $d_0 \ne 0$.
Extend $d_0$ by $0$ outside $F(x)$ to $d : V \to \mathbb{R}$.
**Sign-guiding:** Since $-d$ also satisfies $d|_{F(x)} \in \ker T$ and $-d \ne 0$, replacing $d$ by $-d$ if $\sum_{v \in V} c(v) d(v) > 0$ ensures $\sum_{v \in V} c(v) d(v) \le 0$.

Since $d \ne 0$ is supported on $F(x)$, the finite set $K = \{v \in F(x) : d(v) \ne 0\}$ is nonempty. For each $v \in K$ define
$$t_v = \begin{cases} \dfrac{1 - x(v)}{d(v)} & \text{if } d(v) > 0, \\[6pt] \dfrac{-x(v)}{d(v)} & \text{if } d(v) < 0. \end{cases}$$
Every $t_v > 0$ because $0 < x(v) < 1$. Set $t_+ = \min_{v \in K} t_v > 0$ (attained at some $v^* \in K$), and set $x' = x + t_+ d$. Then:
1. For $v \notin F(x)$, $x'(v) = x(v) \in \{0, 1\}$.
2. For $v \in F(x)$, $x'(v) \in [0, 1]$ (check both signs of $d(v)$ using $t_+ \le t_v$).
3. $x'(v^*) \in \{0, 1\}$, so $F(x') \subseteq F(x) \setminus \{v^*\}$ and hence $|F(x')| < |F(x)|$.
4. $\sum_v c(v) x'(v) = \sum_v c(v) x(v) + t_+ \sum_v c(v) d(v) \le \sum_v c(v) x(v)$.
5. For every $i \in B(x)$, $\sum_v A(i, v) x'(v) = \sum_v A(i, v) x(v) + t_+ (Td)(i) = \sum_v A(i, v) x(v)$.

Apply the induction hypothesis to $x'$ to obtain $\chi \in \{0, 1\}^V$.
- (i) holds since $F(x') \subsetneq F(x)$ and $x' = x$ outside $F(x)$.
- (ii) holds by transitivity $\langle c, \chi \rangle \le \langle c, x' \rangle \le \langle c, x \rangle$.
- For (iii), fix $i \in I$:
  - **Case $i \in B(x)$:** Then $\sum_v A(i, v)(x'(v) - x(v)) = 0$, so $\sum_v A(i, v)(\chi(v) - x(v)) = \sum_v A(i, v)(\chi(v) - x'(v))$. By IH on $x'$, this is either $0$ (when $S_i(x') = \emptyset$) or has absolute value $< \min(|S_i(x')|, \Delta) M_i \le \Delta M_i = \min(|S_i(x)|, \Delta) M_i$!
  - **Case $i \notin B(x)$:** Then $|S_i(x)| \le \Delta$. Because $\chi(v) = x(v)$ for all $v \notin F(x)$:
    $$\sum_{v \in V} A(i, v)(\chi(v) - x(v)) = \sum_{v \in S_i(x)} A(i, v)(\chi(v) - x(v)).$$
    If $S_i(x) = \emptyset$, the sum is $0$. If $|S_i(x)| \ge 1$, every $v \in S_i(x)$ satisfies $0 < x(v) < 1$ and $\chi(v) \in \{0, 1\}$, hence $|\chi(v) - x(v)| < 1$ strictly, so $|A(i, v)(\chi(v) - x(v))| < M_i$ strictly (note $A(i, v) \ne 0 \implies M_i > 0$). Summing over $S_i(x)$ yields strict inequality $< |S_i(x)| M_i = \min(|S_i(x)|, \Delta) M_i$. $\square$

### Corollary A1a (Classical Beck–Fiala 1981 & Integer-Sum Tightening)
For any finite hypergraph $\mathcal{H} : E \to \operatorname{Finset} V$ of max vertex degree $\Delta \ge 1$ ($A(e, v) = \mathbf{1}_{v \in \mathcal{H}(e)}$, $M_e \le 1$):
1. **Fractional `[0, 1]`-Rounding:** For any $x_0 \in [0, 1]^V$ and cost $c$, $\exists \chi \in \{0, 1\}^V$ with $\langle c, \chi \rangle \le \langle c, x_0 \rangle$ and $\forall e \in E$, $|\sum_{v \in \mathcal{H}(e)} (\chi(v) - x_0(v))| < \Delta$.
2. **Integer-Sum Sharpening:** Whenever $\sum_{v \in \mathcal{H}(e)} x_0(v) \in \mathbb{Z}$, the error is an integer strictly less than $\Delta$, hence $|\sum_{v \in \mathcal{H}(e)} (\chi(v) - x_0(v))| \le \Delta - 1$ (**sharp** on $K_3$ with $\Delta = 2, x_0 \equiv 1/2$).
3. **Classical Beck–Fiala `2Δ - 1`:** Setting $x_0 \equiv 1/2$ and $\sigma(v) = 2\chi(v) - 1 \in \{-1, +1\}$ gives $|\sum_{v \in \mathcal{H}(e)} \sigma(v)| = 2|\sum_{v \in \mathcal{H}(e)} (\chi(v) - 1/2)| < 2\Delta$, and since the LHS is an integer,
   $$\forall e \in E,\qquad \left|\sum_{v \in \mathcal{H}(e)} \sigma(v)\right| \le 2\Delta - 1$$
   (and $\le 2\Delta - 2$ whenever $|\mathcal{H}(e)|$ is even), with $|\sigma^{-1}(+1)| \le \lfloor |V|/2 \rfloor$ via $c \equiv 1$.

---

### Theorem A2 (Exact Multicolor Beck–Fiala Theorem — Strict `< 2Δ - 1` via Rank-Deficiency Functional)
Let $\mathcal{H} : E \to \operatorname{Finset} V$ be a finite hypergraph of max vertex degree $\Delta \ge 1$, let $k \ge 2$, let $x_0 : V \to \operatorname{Fin} k \to \mathbb{R}$ satisfy $x_0(v, c) \in [0, 1]$ and $\sum_{c \in \operatorname{Fin} k} x_0(v, c) = 1$ for all $v \in V$, and let $w : V \to \operatorname{Fin} k \to \mathbb{R}$ be any cost matrix.
Then there exists a $k$-coloring $\chi : V \to \operatorname{Fin} k$ such that:
1. **Zero-loss cost:** $\sum_{v \in V} w(v, \chi(v)) \le \sum_{v \in V} \sum_{c \in \operatorname{Fin} k} w(v, c)\, x_0(v, c)$, and
2. **Strict `< 2Δ - 1` multicolor discrepancy:** for EVERY $e \in E$ and EVERY $c \in \operatorname{Fin} k$,
   $$\left|\sum_{v \in \mathcal{H}(e)} \big(\mathbf{1}_{\chi(v) = c} - x_0(v, c)\big)\right| < 2\Delta - 1$$
   (and $\le 2\Delta - 2$ whenever $\sum_{v \in \mathcal{H}(e)} x_0(v, c) \in \mathbb{Z}$).

#### Complete Proof (Zero Probability, Rank-Deficiency Functional $\Lambda$)
Induct strongly on $|F(x)|$ where $F(x) = \{(v, c) \in V \times \operatorname{Fin} k : 0 < x(v, c) < 1\}$.
The inductive invariant keeps $\sum_c x(v, c) = 1$, frozen entries fixed, cost nonincreasing, and for each $(e, c)$ with floating support $S_{e,c}(x) = \{v \in \mathcal{H}(e) : (v, c) \in F(x)\}$: error $= 0$ if $S_{e,c}(x) = \emptyset$, and strictly $< \min(|S_{e,c}(x)|, 2\Delta - 1)$ otherwise.

When $F(x) \ne \emptyset$, define:
- $V_{\text{frac}}(x) = \{v \in V : \exists c,\, (v, c) \in F(x)\}$. For every $v \in V_{\text{frac}}(x)$, $F_v(x) = \{c : (v, c) \in F(x)\}$ cannot have cardinality $1$ (since $\sum_c x(v, c) = 1 \in \mathbb{Z}$ and all other terms lie in $\{0, 1\}$), so $|F_v(x)| \ge 2$. Summing gives
  $$2\,|V_{\text{frac}}(x)| \le |F(x)|.$$
- $B(x) = \{(e, c) \in E \times \operatorname{Fin} k : |S_{e,c}(x)| \ge 2\Delta\}$. Double-counting incidences between $B(x)$ and $F(x)$:
  $$2\Delta\,|B(x)| \le \sum_{(e, c) \in B(x)} |S_{e,c}(x)| = \sum_{(v, c) \in F(x)} \deg_{B}(v, c) \le \Delta\,|F(x)|,$$
  where $\deg_B(v, c) = |\{e \in E : v \in \mathcal{H}(e) \land (e, c) \in B(x)\}| \le \deg_{\mathcal{H}}(v) \le \Delta$. Since $\Delta \ge 1$, dividing by $\Delta$ gives $2\,|B(x)| \le |F(x)|$.
- Adding both inequalities yields $|V_{\text{frac}}(x)| + |B(x)| \le |F(x)|$.

Define $T : (F(x) \to \mathbb{R}) \to (V_{\text{frac}}(x) \oplus B(x) \to \mathbb{R})$ by
$$(Td)(\operatorname{inl} v) = \sum_{c \in F_v(x)} d(v, c), \qquad (Td)(\operatorname{inr}(e, c)) = \sum_{v \in S_{e,c}(x)} d(v, c).$$
We prove $\ker T \ne \{0\}$ in two cases:
- **Case 1 ($|V_{\text{frac}}(x)| + |B(x)| < |F(x)|$):** $\operatorname{finrank}(\operatorname{range} T) \le |V_{\text{frac}}(x)| + |B(x)| < |F(x)|$, so $\ker T \ne \{0\}$ by rank-nullity.
- **Case 2 ($|V_{\text{frac}}(x)| + |B(x)| = |F(x)|$):** Both $2|V_{\text{frac}}(x)| \le |F(x)|$ and $2|B(x)| \le |F(x)|$ must be equalities. Equality in the incidence sum forces $\deg_B(v, c) = \Delta$ for **every** $(v, c) \in F(x)$. Define the linear functional $\Lambda : (V_{\text{frac}}(x) \oplus B(x) \to \mathbb{R}) \to \mathbb{R}$ by
  $$\Lambda(y) = \sum_{(e, c) \in B(x)} y(\operatorname{inr}(e, c)) - \Delta \sum_{v \in V_{\text{frac}}(x)} y(\operatorname{inl} v).$$
  Then for EVERY $d : F(x) \to \mathbb{R}$:
  $$\Lambda(Td) = \sum_{(e, c) \in B(x)} \sum_{v \in S_{e,c}(x)} d(v, c) - \Delta \sum_{v \in V_{\text{frac}}(x)} \sum_{c \in F_v(x)} d(v, c) = \sum_{(v, c) \in F(x)} \big(\deg_B(v, c) - \Delta\big)\,d(v, c) = 0.$$
  Hence $\operatorname{range}(T) \le \ker(\Lambda)$. Since $F(x) \ne \emptyset$, pick $v_0 \in V_{\text{frac}}(x)$; evaluating $\Lambda$ on the indicator $\delta_{\operatorname{inl} v_0}$ gives $-\Delta \ne 0$, so $\ker(\Lambda) < \top$ strictly, giving $\operatorname{finrank}(\operatorname{range} T) \le \operatorname{finrank}(\ker \Lambda) = |V_{\text{frac}}(x)| + |B(x)| - 1 = |F(x)| - 1 < |F(x)|$, and hence $\ker T \ne \{0\}$!

Pick $d \ne 0$ in $\ker T$, sign-guide so $\langle w, d \rangle \le 0$, and push $x' = x + t_+ d$ to the first box boundary $0$ or $1$. Because $(Td)(\operatorname{inl} v) = 0$, every vertex simplex sum $\sum_c x'(v, c) = 1$ is preserved; every $(e, c) \in B(x)$ is preserved; $|F(x')| < |F(x)|$; and every $(e, c) \notin B(x)$ has $|S_{e,c}(x)| \le 2\Delta - 1$, giving strict discrepancy $< 2\Delta - 1$. At termination $F(x_m) = \emptyset$, each row has a unique $1$ defining $\chi : V \to \operatorname{Fin} k$. $\square$

### Cross-Target Bridges (Part A)
- **`NL` (Deterministic Acyclic 2- & $k$-Coloring):** If every vertex of a digraph $D$ lies in $\le \Delta$ directed cycles and every directed cycle has length $\ge 2\Delta$, Corollary A1a yields a 2-coloring $\sigma : V \to \{-1, +1\}$ with $|\sum_{v \in C} \sigma(v)| \le 2\Delta - 1 < |C|$, so NO directed cycle is monochromatic ($\vec{\chi}(D) \le 2$ deterministically, with smaller class $\le \lfloor |V|/2 \rfloor$). For $k$ colors, girth $\ge \lceil \frac{k}{k-1}(2\Delta - 1) \rceil$ gives $\vec{\chi}(D) \le k$ via Theorem A2.
- **`Woodall` (Deterministic $k$-Dijoin / $k$-Transversal Packing):** For any hypergraph (e.g. minimal dicuts of $D$) with max element-degree $\Delta \ge 1$ and minimum edge size $\tau_{\min} \ge k(2\Delta - 1)$, Theorem A2 with $x_0 \equiv 1/k$ yields $k$ color classes with $\chi_c(e) > |e|/k - (2\Delta - 1) \ge 0$, hence $\chi_c(e) \ge 1$ for every $(e, c)$: **$k$ pairwise disjoint transversals (dijoins)** deterministically! (For $k = 2$, Corollary A1a sharpens the threshold to $\tau_{\min} \ge 2\Delta$.)
- **`ES` (Balanced Dominating/Hitting Extraction):** Sign-guided Beck–Fiala with $x_0 \equiv 1/2$, $c \equiv 1$ extracts $S \subseteq V$ with $|S| \le \lfloor |V|/2 \rfloor$ hitting every hyperedge of size $\ge 2\Delta$ (e.g., closed in-neighborhoods $N^-[v]$).
- **`Tuza` (Zero-Cost-Loss Triangle-Cover Rounding):** Given any fractional triangle-cover $x_0$ on a graph where each edge lies in $\le \Delta$ triangles and every triangle has $x_0(T) \ge \Delta$, sign-guided Beck–Fiala outputs an integral triangle cover $\chi$ with $|\chi| \le \sum_e x_0(e)$ (zero cost blowup!).

---

## Part B — Lau–Ravi–Singh Iterative LP Rounding (Basic-Solution Sparsity, Laminar Bounds, Jain `1/2`, Singh–Lau `+1` & `+(r-1)`)

### Theorem B1 (Extreme-Point Basis Extraction & Basic-Solution Sparsity)
Let $P = \{x : E \to \mathbb{R} \mid (\forall e,\, 0 \le x(e) \le 1) \land (\forall i \in I,\, \sum_e A(i, e) x(e) \bowtie_i b(i))\}$ (where each $\bowtie_i \in \{\le, \ge, =\}$).
Call $x \in P$ an **extreme point** if $\forall d : E \to \mathbb{R}$, $x + d \in P \land x - d \in P \implies d = 0$.
Let $F(x) = \{e \in E : 0 < x(e) < 1\}$ and $I_{\text{tight}}(x) = \{i \in I : \sum_e A(i, e) x(e) = b(i)\}$.
1. **Injectivity & Basis Extraction:** If $x$ is an extreme point of $P$, then the restriction map $T_{\text{tight}} : (F(x) \to \mathbb{R}) \to (I_{\text{tight}}(x) \to \mathbb{R})$ is injective ($\ker T_{\text{tight}} = \{0\}$), and there exists $L \subseteq I_{\text{tight}}(x)$ whose restricted rows $\{r_i|_{F(x)}\}_{i \in L}$ are linearly independent and satisfy $|L| = |F(x)|$.
2. **Double-Counting Sparsity Dichotomy:** For any basic basis $L \subseteq I_{\text{tight}}(x)$ with $|L| = |F(x)|$ (or merely $|F(x)| \le |L|$): if every $e \in F(x)$ appears in at most $d$ constraints of $L$ and every $i \in L$ has fractional support $|\{e \in F(x) : A(i, e) \ne 0\}| \ge k$, then
   $$k\,|F(x)| \le k\,|L| \le d\,|F(x)|.$$
   Consequently, whenever $k > d$ and $F(x) \ne \emptyset$, **at least one tight constraint $i \in L$ has fractional support size $\le k - 1$** (and if every tight constraint has fractional support $\ge k > d$, then $F(x) = \emptyset$, i.e. $x \in \{0, 1\}^E$ is integral!).

#### Proof Sketch
(1) If $d \in \ker T_{\text{tight}}$ is nonzero (extended by $0$ outside $F(x)$), let $\varepsilon = \min\big(\{\min(x(e), 1-x(e))/|d(e)| : d(e) \ne 0\} \cup \{|\sum_e A(i,e)x(e) - b(i)| / |\sum_e A(i,e)d(e)| : i \notin I_{\text{tight}}(x), \sum_e A(i,e)d(e) \ne 0\}\big) > 0$. Then $x \pm \varepsilon d \in P$, contradicting extremality. Injectivity of $T_{\text{tight}}$ implies the row space $\operatorname{span}\{r_i|_{F(x)} : i \in I_{\text{tight}}(x)\}$ has full dimension $|F(x)|$ (its annihilator is $\ker T_{\text{tight}} = \{0\}$); extracting a basis from the finite generating family yields $L \subseteq I_{\text{tight}}(x)$ of size $|L| = |F(x)|$.
(2) Immediate double counting of $\{(i, e) \in L \times F(x) : A(i, e) \ne 0\}$. $\square$

---

### Theorem B2 (Exact Sharp Laminar Family Size Bound)
Let $\mathcal{L} \subseteq \operatorname{Finset} V$ be a laminar family (`DATG.Core.TotalUnimodularity.IsLaminar ℒ`) with $\emptyset \notin \mathcal{L}$. Let $c(\mathcal{L})$ be the number of inclusion-maximal elements of $\mathcal{L}$ and $U(\mathcal{L}) = \bigcup_{S \in \mathcal{L}} S$. Then:
$$|\mathcal{L}| \le 2\,|U(\mathcal{L})| - c(\mathcal{L}).$$
In particular, if $|V| \ge 1$ then $|\mathcal{L}| \le 2|V| - 1$ (sharp on full binary trees), and if $|V| \ge 2$ and $V \notin \mathcal{L}$ then $|\mathcal{L}| \le 2|V| - 2$.

#### Proof
Strong induction on $|\mathcal{L}|$:
- $\mathcal{L} = \emptyset$: $0 \le 0$.
- $c(\mathcal{L}) \ge 2$: The maximal sets $M_1, \dots, M_p$ ($p = c(\mathcal{L}) \ge 2$) are pairwise disjoint by laminarity. Partition $\mathcal{L} = \bigsqcup_{j=1}^p \mathcal{L}_j$ where $\mathcal{L}_j = \{S \in \mathcal{L} : S \subseteq M_j\}$ has unique maximal element $M_j$ ($c(\mathcal{L}_j) = 1$) and $|\mathcal{L}_j| < |\mathcal{L}|$. By IH:
  $$|\mathcal{L}| = \sum_{j=1}^p |\mathcal{L}_j| \le \sum_{j=1}^p (2|M_j| - 1) = 2|U(\mathcal{L})| - p.$$
- $c(\mathcal{L}) = 1$: Let $M$ be the unique maximal element and $\mathcal{L}' = \mathcal{L} \setminus \{M\}$.
  - If $\mathcal{L}' = \emptyset$: $|\mathcal{L}| = 1 \le 2|M| - 1$ since $M \ne \emptyset$.
  - If $c(\mathcal{L}') \ge 2$: $|\mathcal{L}| = 1 + |\mathcal{L}'| \le 1 + (2|U(\mathcal{L}')| - c(\mathcal{L}')) \le 1 + 2|M| - 2 = 2|M| - 1$.
  - If $c(\mathcal{L}') = 1$: let $M' \subsetneq M$ be the unique maximal element of $\mathcal{L}'$, so $|U(\mathcal{L}')| = |M'| \le |M| - 1$; then $|\mathcal{L}| = 1 + |\mathcal{L}'| \le 1 + (2|M'| - 1) = 2|M'| \le 2|M| - 2 < 2|M| - 1$. $\square$

---

### Theorem B3 (5-Line Algebraic Token Proof of Jain's `1/2`-Theorem, 2001)
Let $G = (V, E)$ be a finite undirected multigraph (with endpoints $u(e), v(e) \in V$, $u(e) \ne v(e)$), let $x^* : E \to \mathbb{R}$ satisfy $0 < x^*(e) < 1$ for all $e \in E$, and let $\mathcal{L} \subseteq \operatorname{Finset} V$ be a laminar family of nonempty proper subsets such that:
1. $|\mathcal{L}| = |E| > 0$,
2. The cut incidence vectors $\{\chi_{\delta(S)} : E \to \mathbb{R}\}_{S \in \mathcal{L}}$ are linearly independent over $\mathbb{R}$,
3. For every $S \in \mathcal{L}$, $\sum_{e \in \delta(S)} x^*(e) = f(S) \in \mathbb{Z}_{\ge 1}$.

**Then there exists $e \in E$ such that $x^*(e) \ge 1/2$.**

#### Complete Proof (Zero Case Analysis, Zero Tree Induction!)
Suppose for contradiction that $0 < x^*(e) < 1/2$ for ALL $e \in E$.
Assign each edge $e = \{u, v\} \in E$ a **total budget of $1$ token**, distributed to sets in $\mathcal{L}$ as:
- $x^*(e) > 0$ tokens to $S_u$ (the unique inclusion-minimal set in $\mathcal{L}$ containing $u$, if any),
- $x^*(e) > 0$ tokens to $S_v$ (the unique inclusion-minimal set in $\mathcal{L}$ containing $v$, if any),
- $1 - 2 x^*(e) > 0$ tokens to $S_{uv}$ (the unique inclusion-minimal set in $\mathcal{L}$ containing $\{u, v\}$, if any).

Because $x^*(e) + x^*(e) + (1 - 2x^*(e)) = 1$, the total tokens received across all $S \in \mathcal{L}$ satisfy $\sum_{S \in \mathcal{L}} \operatorname{tok}(S) \le |E|$.
Fix any $S \in \mathcal{L}$ with laminar children $C_1, \dots, C_q$ ($U = \bigcup_{j=1}^q C_j$, $A = S \setminus U$), and set
$$c_S(e) := \mathbf{1}_{e \in \delta(S)} - \sum_{j=1}^q \mathbf{1}_{e \in \delta(C_j)}.$$
Partition all edges $e = \{u, v\} \in E$ into five disjoint classes relative to $(S, C_1, \dots, C_q)$:
- **Type (i)** ($u \in A, v \notin S$): $c_S(e) = +1$, gives $x^*(e) = 0 + c_S(e) x^*(e) > 0$ to $S$.
- **Type (ii)** ($u \in A, v \in C_j$): $c_S(e) = -1$, gives $x^*(e) + (1 - 2x^*(e)) = 1 - x^*(e) = 1 + c_S(e) x^*(e) > 0$ to $S$.
- **Type (iii)** ($u, v \in A$): $c_S(e) = 0$, gives $2x^*(e) + (1 - 2x^*(e)) = 1 = 1 + c_S(e) x^*(e) > 0$ to $S$.
- **Type (iv)** ($u \in C_i, v \in C_j, i \ne j$): $c_S(e) = -2$, gives $1 - 2x^*(e) = 1 + c_S(e) x^*(e) > 0$ to $S$.
- **Type (v)** (all other edges: $C_j \leftrightarrow \text{out } S$, inside some $C_j$, or outside $S$): $c_S(e) = 0$, gives $0$ to $S$.

Summing over all $e \in E$ yields the **exact algebraic identity**:
$$\operatorname{tok}(S) = |E_{\text{ii}}(S)| + |E_{\text{iii}}(S)| + |E_{\text{iv}}(S)| + \sum_{e \in E} c_S(e)\,x^*(e) = |E_{\text{ii}}(S)| + |E_{\text{iii}}(S)| + |E_{\text{iv}}(S)| + f(S) - \sum_{j=1}^q f(C_j) \in \mathbb{Z}!$$
By linear independence of $\mathcal{L}$, $\chi_{\delta(S)} \ne \sum_{j=1}^q \chi_{\delta(C_j)}$, so at least one edge of Type (i), (ii), or (iv) exists; every such edge contributes strictly positive tokens to $S$. Therefore $\operatorname{tok}(S)$ is a strictly positive integer, so **$\operatorname{tok}(S) \ge 1$ for every $S \in \mathcal{L}$**!

Finally, since $\mathcal{L} \ne \emptyset$, pick an inclusion-maximal set $R \in \mathcal{L}$. Because $\sum_{e \in \delta(R)} x^*(e) = f(R) \ge 1$, there exists $e_0 = \{u_0, v_0\} \in \delta(R)$ with $u_0 \in R, v_0 \notin R$. Since $R$ is maximal in $\mathcal{L}$, no set in $\mathcal{L}$ contains $\{u_0, v_0\}$, so $S_{u_0 v_0}$ does not exist and $e_0$'s co-edge token $1 - 2x^*(e_0) > 0$ goes to **nobody**! Therefore:
$$|\mathcal{L}| \le \sum_{S \in \mathcal{L}} \operatorname{tok}(S) \le |E| - (1 - 2x^*(e_0)) < |E| = |\mathcal{L}|,$$
contradiction! $\square$

---

### Theorem B4 (Singh–Lau 2007 Additive-`+1` & Generalized `r`-Uniform Additive-`+(r-1)` Iterative Dropping)
Let $H = (V, E)$ be a finite $r$-bounded hypergraph ($r \ge 2$; every $e \in E$ is a `Finset V` with $1 \le |e| \le r$), let $x^* : E \to \mathbb{R}$ satisfy $0 < x^*(e) < 1$ for all $e \in E$, and let $\mathcal{L} \subseteq \operatorname{Finset} V$ be a laminar family together with a vertex set $W \subseteq V$ such that:
1. $|E| = |\mathcal{L}| + |W| > 0$,
2. The incidence vectors $\{\chi_{E(S)}\}_{S \in \mathcal{L}} \cup \{\chi_{\delta(v)}\}_{v \in W}$ are linearly independent over $\mathbb{R}$ (where $E(S) = \{e \in E : e \subseteq S\}$ and $\delta(v) = \{e \in E : v \in e\}$),
3. $\forall S \in \mathcal{L},\; \sum_{e \in E(S)} x^*(e) = f(S) \in \mathbb{Z}$, and $\forall v \in W,\; \sum_{e \in \delta(v)} x^*(e) = B_v \in \mathbb{Z}$.

**Then there exists $v \in W$ such that $|\delta_E(v)| \le B_v + r - 1$.**
- At $r = 2$ (graphs / spanning trees / graphic matroids): **$\exists v \in W,\; |\delta_E(v)| \le B_v + 1$** (Singh–Lau 2007!).
- At $r = 3$ (triangles / `Tuza` 3-uniform hypergraphs): **$\exists v \in W,\; |\delta_E(v)| \le B_v + 2$** (exact sharpness verified in `p5_verify_exact.py`!).

#### Complete 8-Line Proof
Suppose for contradiction that $|\delta_E(v)| \ge B_v + r$ for ALL $v \in W$.
Give every hyperedge $e \in E$ a **budget of $r$ tokens**, distributed as:
- $1 - x^*(e) > 0$ tokens to each vertex $v \in e \cap W$,
- $r \cdot x^*(e) > 0$ tokens to $S_e$ (the unique inclusion-minimal set in $\mathcal{L}$ containing $e$, if any).

Because $|e \cap W| \le |e| \le r$, each hyperedge spends at most $|e|(1 - x^*(e)) + r x^*(e) \le r(1 - x^*(e)) + r x^*(e) = r$ tokens, with **strict** unspent slack if $|e \cap W| < r$ OR if no $S \in \mathcal{L}$ contains $e$. Thus:
$$\sum_{S \in \mathcal{L}} \operatorname{tok}(S) + \sum_{v \in W} \operatorname{tok}(v) \le r\,|E| = r\,|\mathcal{L}| + r\,|W|.$$
Now lower-bound both sums:
- For every $S \in \mathcal{L}$ with children $C_1, \dots, C_q$: the edges with $S_e = S$ are precisely $E_{\text{new}}(S) := E(S) \setminus \bigcup_{j=1}^q E(C_j)$, which is nonempty by linear independence of $\mathcal{L}$ (since $\chi_{E(S)} \ne \sum_{j=1}^q \chi_{E(C_j)}$). Since every $x^*(e) > 0$:
  $$\operatorname{tok}(S) = r \sum_{e \in E_{\text{new}}(S)} x^*(e) = r\left(f(S) - \sum_{j=1}^q f(C_j)\right) \in r \cdot \mathbb{Z}_{>0} \implies \operatorname{tok}(S) \ge r.$$
- For every $v \in W$:
  $$\operatorname{tok}(v) = \sum_{e \in \delta_E(v)} (1 - x^*(e)) = |\delta_E(v)| - B_v \ge r.$$

Therefore equality MUST hold everywhere! In particular, every $e \in E$ has zero unspent slack, forcing:
1. $|e \cap W| = r$ (so $|e| = r$ and $e \subseteq W$ for every $e \in E$), and
2. every $e \in E$ is contained in a unique inclusion-maximal set $R_i$ of $\mathcal{L}$ (let $R_1, \dots, R_p$ be the maximal sets of $\mathcal{L}$).

Hence for EVERY $e \in E$:
$$\sum_{v \in W} \chi_{\delta(v)}(e) = |e \cap W| = r = r \sum_{i=1}^p \chi_{E(R_i)}(e),$$
yielding the nontrivial linear relation $\sum_{v \in W} \chi_{\delta(v)} - r \sum_{i=1}^p \chi_{E(R_i)} = 0$ (since $E \ne \emptyset \implies W \ne \emptyset$), contradicting linear independence! $\square$

### Theorem B4' (Laminar Directed-Cut Integrality via Directed Token Rule — `Woodall` Bridge)
Using the exact same 1-token argument on directed cuts $\delta^+(S)$ with $x^*(e) \in (0, 1)$: send $x^*(e)$ to $S_{u(e)}$ (if $v(e) \notin S_{u(e)}$) and $1 - x^*(e)$ to $S_{u(e) v(e)}$ (if $u(e)$ lies in a child of $S_{u(e)v(e)}$). Every $S \in \mathcal{L}$ receives $\operatorname{tok}(S) \in \mathbb{Z}_{>0}$, while any arc crossing a maximal set leaves $1 - x^*(e) > 0$ unspent $\implies |\mathcal{L}| < |E|$, proving every basic point of a laminar directed-cut system is already $\{0, 1\}$-integral (unifying with `DATG.Core.LucchesiYounger`).

### Theorem B5 (Generic Iterative Rounding Induction Meta-Theorems)
1. **Multiplicative-$\alpha$ Meta-Theorem (`iterative_round_mult`):** Given finite $E$, nonnegative costs $c : E \to \mathbb{R}_{\ge 0}$, and a hereditary LP family where every nonempty active residual instance admits an optimal solution $x^*$ with either $\exists e,\, x^*(e) = 0$ (drop $e$) or $\exists e,\, x^*(e) \ge 1/\alpha$ (fix $e$ to $1$ with residual feasibility preserved), strong induction on $|E|$ yields an integral feasible $\chi \in \{0, 1\}^E$ with $\langle c, \chi \rangle \le \alpha \langle c, x_0^* \rangle$. Instantiated with Theorem B3 $\implies$ **Factor-2 Iterative Rounding for Weakly-Supermodular Cut Covering**!
2. **Additive-$+\beta$ Constraint-Dropping Meta-Theorem (`iterative_round_add`):** Given active `(E, W)` with hard constraints and soft upper bounds $a_w^\top x \le B_w$ ($a_{w,e} \in \{0, 1\}$), if every optimal basic solution $x^*$ has either $x^*(e) \in \{0, 1\}$ or $\exists w \in W$ with $\sum_{e \in E} a_{w, e} \le B_w + \beta$, strong induction on $|E| + |W|$ yields an integral $\chi \in \{0, 1\}^E$ satisfying all hard constraints, **zero cost blowup** $\langle c, \chi \rangle \le \langle c, x_0^* \rangle$, and $a_w^\top \chi \le B_w + \beta$ for all $w \in W$. Instantiated with Theorem B4 $\implies$ **Singh–Lau (2007) Cost-Optimal Additive-`+1` Degree-Bounded Spanning Tree** (verified on the fractional Net Graph: `LP_OPT = 1/2`, output tree cost `0 ≤ 1/2`, max degree `3 ≤ 2 + 1`!).

---

## Part C — Negatively-Correlated Pipage / Pair-Swap Rounding (`ES`, `NL`, `Tuza`)

### Lemma C0 (Exact Algebraic 1D Swap Convexity/Concavity Identity)
For any quadratic $q(t) = A + Bt + C t^2$ over an ordered field and any $t_+, t_- > 0$:
$$t_- q(t_+) + t_+ q(-t_-) - (t_+ + t_-)\, q(0) = C \cdot t_+ t_- (t_+ + t_-).$$
Consequently:
- If $C \le 0$ (**swap-concave**): $\min(q(t_+), q(-t_-)) \le q(0)$, and under weights $p_+ = \frac{t_-}{t_+ + t_-}$, $p_- = \frac{t_+}{t_+ + t_-}$: $\mathbb{E}[q(T)] = p_+ q(t_+) + p_- q(-t_-) \le q(0)$.
- If $C \ge 0$ (**swap-convex**): $\max(q(t_+), q(-t_-)) \ge q(0)$, and $\mathbb{E}[q(T)] \ge q(0)$.

### Theorem C1 (Deterministic Partition & Bipartite Pipage Rounding)
1. **Partition Polytope (`pipage_partition_deterministic`):** Let $V = \bigsqcup_{i=1}^m B_i$ be partitioned into blocks with integer budgets $k_i \in \mathbb{N}$, and let $x_0 \in [0, 1]^V$ satisfy $\sum_{v \in B_i} x_0(v) = k_i$ for all $i$. Call $\Phi : [0, 1]^V \to \mathbb{R}$ **pair-concave** (resp. **pair-convex**) if for every $x \in [0, 1]^V$, every $u \ne v$ in the same block $B_i$, and all $t_+, t_- > 0$ with $x + t_+(e_u - e_v), x - t_-(e_u - e_v) \in [0, 1]^V$, we have $t_- \Phi(x + t_+(e_u - e_v)) + t_+ \Phi(x - t_-(e_u - e_v)) \le (t_+ + t_-)\Phi(x)$ (resp. $\ge$).
   Then by strong induction on $|F(x)|$ (in $\le |V|$ steps), there exists $\chi \in \{0, 1\}^V$ preserving ALL exact block cardinalities $\sum_{v \in B_i} \chi(v) = k_i$ and satisfying $\Phi(\chi) \le \Phi(x_0)$ (resp. $\Phi(\chi) \ge \Phi(x_0)$).
2. **Exact Four Canonical Potential Classes (Certified by Lemma C0):**
   - **Hyperedge Miss Potential (Pair-Concave):** $\Psi_{\text{miss}}(x) = \sum_{e \in E} w_e \prod_{v \in e} (1 - x_v)$ ($w_e \ge 0$). Along $e_u - e_v$: if $\{u, v\} \subseteq e$, $C_e = -w_e \prod_{z \in e \setminus \{u, v\}} (1 - x_z) \le 0$; else $C_e = 0$.
   - **Monochromatic Hyperedge Potential (Pair-Concave):** $\Psi_{\text{mono}}(x) = \sum_{e \in E} w_e \big(\prod_{v \in e} x_v + \prod_{v \in e} (1 - x_v)\big)$ ($w_e \ge 0$). Both terms have $C \le 0$!
   - **Pairwise Conflict / Edge-Count Quadratic (Pair-Concave):** $Q_G(x) = \sum_{\{u, v\} \in E(G)} w_{uv} x_u x_v$ ($w_{uv} \ge 0$). Along $e_u - e_v$, $C = -w_{uv} \le 0$!
   - **Submodular Multilinear Extension (Pair-Convex):** $F(x) = \sum_{S \subseteq V} f(S) \prod_{v \in S} x_v \prod_{v \notin S} (1 - x_v)$ for any submodular $f$ (e.g. coverage $F_{\text{cov}}(x) = \sum_e w_e (1 - \prod_{v \in e}(1 - x_v))$): $C = -\frac{\partial^2 F}{\partial x_u \partial x_v}(x) \ge 0$!
3. **Bipartite Degree-Preserving Even-Cycle Pipage (`pipage_bipartite_cycle`):** For any bipartite graph $G = (L \cup R, E)$ and $x_0 \in [0, 1]^E$ with integer vertex degrees $\sum_{e \ni v} x_0(e) = d_v \in \mathbb{N}$ for all $v \in L \cup R$, whenever $F(x) \ne \emptyset$ the fractional subgraph has minimum degree $\ge 2$ and thus contains an even cycle $C$. Stepping along $x + t \sigma_C$ ($\sigma_C \in \{\pm 1\}^C$ alternating) preserves all degrees in $L$ and $R$ and strictly reduces $|F(x)|$ for any cycle-concave objective (including all linear objectives).

### Theorem C2 (Randomized Pair-Swap Rounding — Exact Negative Cylinder Dependence & Pure-Polynomial MGF Domination)
For any $x_0 \in P_{\text{part}}$, randomized pair-swap rounding (choosing $x + t_+(e_u - e_v)$ with probability $p_+ = \frac{t_-}{t_+ + t_-}$ and $x - t_-(e_u - e_v)$ with probability $p_- = \frac{t_+}{t_+ + t_-}$) produces by induction on $|F(x)|$ a **finite-support probability distribution $\mu$** on $P_{\text{part}} \cap \{0, 1\}^V$ (formalized purely as a finite `Finsupp` / list of pairs $(\chi_j, \lambda_j)$ with $\lambda_j \ge 0, \sum_j \lambda_j = 1$ — zero measure theory!) satisfying:
1. **Exact Marginals:** $\forall v \in V,\; \mathbb{E}_\mu[\chi(v)] = x_0(v)$.
2. **Exact Block Cardinalities:** $\forall \chi \in \operatorname{supp}(\mu), \forall i,\; \sum_{v \in B_i} \chi(v) = k_i$.
3. **Exact Two-Sided Negative Cylinder Dependence:** For EVERY subset $S \subseteq V$,
   $$\mathbb{P}_\mu[\forall v \in S,\; \chi(v) = 1] \le \prod_{v \in S} x_0(v) \qquad \text{AND} \qquad \mathbb{P}_\mu[\forall v \in S,\; \chi(v) = 0] \le \prod_{v \in S} (1 - x_0(v)).$$
4. **Pure-Polynomial Zero-Transcendental MGF Domination:** For EVERY uniform-sign vector $z : V \to \mathbb{R}$ (all $z_v \ge 0$, OR all $z_v \le 0$):
   $$\mathbb{E}_\mu\left[\prod_{v \in V} \big(1 + z_v \chi(v)\big)\right] \le \prod_{v \in V} \big(1 + z_v x_0(v)\big).$$
   *(Proof: along $e_u - e_v$, $(1 + z_u(x_u + t))(1 + z_v(x_v - t))$ has quadratic coefficient $C = -z_u z_v \le 0$ because $z_u, z_v$ share the same sign! Setting $z_v = e^{\lambda a_v} - 1$ immediately recovers full Chernoff–Hoeffding exponential MGF domination on BOTH tails.)*

### Cross-Target Bridges (Part C)
- **`Tuza`:** Deterministic pipage on $\Psi_{\text{miss}}$ beats independent random edge deletion on every triangle hypergraph while holding exact edge-deletion count $k$ (on $K_5$ with $k = 4$, `p5_verify_exact.py` rounds $x_0 \equiv 2/5$ from $\Psi_{\text{miss}} = 54/25$ down to $0$, recovering an exact 4-edge triangle transversal!).
- **`NL`:** Deterministic pipage on $\Psi_{\text{mono}}$ with $k = \lfloor |V|/2 \rfloor$ deterministically extracts strictly balanced acyclic 2-colorings whenever $\sum_{C} 2^{1 - |C|} < 1$ (verified on an 8-vertex directed 4-cycle system: `3/4 -> 0`, exact 4–4 balanced proper 2-coloring!).
- **`ES`:** Pipage minimizes pairwise conflict arcs $\sum_{(u,v) \in A} \chi(u)\chi(v)$ AND unabsorbed vertices $\sum_w \prod_{u \in N^-[w]}(1 - \chi(u))$ simultaneously at exact size $k \le \lfloor |V|/2 \rfloor$, strictly outperforming independent sampling on every negatively correlated block.

---

## Part D — Depth-`L` Alternating Hypergraph Augmentation: Complete Elementary Proof of All-`r`, All-`L` Hurkens–Schrijver (`Tuza` & `BT`)

### Theorem D1 (Hurkens–Schrijver 1989 — Exact All-$r \ge 3$, All-$p = L + 1 \ge 1$ Packing Ratio)
Let $H = (V, \mathcal{E})$ be any finite $r$-bounded hypergraph ($r \ge 3$; $\forall e \in \mathcal{E},\; |e| \le r$).
Let $M \subseteq \mathcal{E}$ be a packing (pairwise disjoint hyperedges) that is **$L$-locally optimal** ($L \ge 0$): no subset $X \subseteq \mathcal{E}$ of pairwise disjoint hyperedges with $|X| \le L + 1$ satisfies $|\{e \in M : \exists f \in X,\; e \cap f \ne \emptyset\}| < |X|$.
Let $p := L + 1 \ge 1$. Then for EVERY packing $M^* \subseteq \mathcal{E}$:
$$|M^*| \le \rho(r, p)\,|M|,$$
where the exact Hurkens–Schrijver constant is:
$$\rho(r, 2k - 1) = \frac{r(r - 1)^k - r}{2(r - 1)^k - r} \quad (k \ge 1), \qquad \rho(r, 2k) = \frac{r(r - 1)^k - 2}{2(r - 1)^k - 2} \quad (k \ge 1).$$

Exact values verified in `p5_verify_exact.py`:
- **$r = 3$ (`Tuza` triangles & `BT` directed $C_3$s):**
  - $L = 0$ ($p = 1$): **$3$**
  - $L = 1$ ($p = 2$, no 1-for-2 swap): **$2$**
  - $L = 2$ ($p = 3$, no 2-for-3 swap): **$9/5 = 1.8$**
  - $L = 3$ ($p = 4$, no 3-for-4 swap): **$5/3 \approx 1.667$**
  - $L = 4$ ($p = 5$, no 4-for-5 swap): **$21/13 \approx 1.615$**
  - $L = 5$ ($p = 6$, no 5-for-6 swap): **$11/7 \approx 1.571$**
  - Limit $L \to \infty$: **$3/2$**!
- **$r = 4$ (`BT` directed $\le 4$-cycles):** $4,\; 5/2,\; 16/7,\; 17/8,\; 52/25,\; 53/26 \searrow 2$.

#### Complete Elementary Proof (BFS Distance-Layer Dual Weights + Disjoint-Tree Forest-Hall Lemma)
Form the bipartite conflict graph $G = (A, B)$ with $A = M^*$, $B = M$, and $a \sim b \iff a \cap b \ne \emptyset$.
Because $M$ and $M^*$ are packings of $r$-bounded hyperedges:
1. Every $b \in B$ satisfies $\deg_G(b) \le r$ (we do NOT even need $\deg_G(a) \le r$!).
2. By $L$-local optimality, **($p$-Hall condition):** $\forall X \subseteq A,\; |X| \le p \implies |N_G(X)| \ge |X|$.

**Base case $p = 1$:** Every $a \in A$ has $\deg_G(a) \ge 1$, so $|A| \le \sum_{a \in A} \deg_G(a) = \sum_{b \in B} \deg_G(b) \le r |B| = \rho(r, 1)|B|$.

**General case $p \ge 2$:** Partition $A = A_1 \sqcup A_2 \sqcup A_{\ge 3}$ where $A_1 = \{a : \deg_G(a) = 1\}$, $A_2 = \{a : \deg_G(a) = 2\}$, $A_{\ge 3} = \{a : \deg_G(a) \ge 3\}$ (no $a$ has degree $0$ since $p \ge 1$).
Let $U_0 = N_G(A_1) \subseteq B$. Because $p \ge 2$, no two vertices of $A_1$ can share a neighbor in $B$, so every $u \in U_0$ has a unique leaf $\ell_u \in A_1$ and $|A_1| = |U_0|$.
View $H_2 = (B, A_2)$ as a multigraph on vertex set $B$ whose edges are $A_2$.
Set the layer horizon:
$$s := \begin{cases} k - 1 & \text{if } p = 2k \;\;(k \ge 1), \\ k - 2 & \text{if } p = 2k - 1 \;\;(k \ge 2). \end{cases}$$
Define BFS distance layers $U_0, U_1, \dots, U_s \subseteq B$ from $U_0$ in $H_2$: $U_j = \{b \in B : \operatorname{dist}_{H_2}(b, U_0) = j\}$, and set $W = B \setminus \bigcup_{j=0}^s U_j$.

**Lemma D1a (Disjoint-Tree Forest Lemma):**
1. Let $T = \{a \in A_2 : \exists j \in \{0, \dots, s - 1\},\; a \text{ connects } U_j \text{ and } U_{j+1}\}$. Then:
   - Every $b \in U_{j+1}$ ($0 \le j \le s - 1$) has a **unique** edge in $T$ back to $U_j$ (hence $|T| = \sum_{j=1}^s |U_j|$ and $T$ is a forest of rooted trees with roots $U_0$).
   - There are **zero** edges of $H_2$ inside $U_j$ for $0 \le j \le s - 1$ (when $p = 2k$) or for $0 \le j \le s$ (when $p = 2k - 1$).
   - There are **zero** parallel edges of $H_2$ incident to any $U_j$ with $j \le s - 1$ (when $p = 2k$) or $j \le s$ (when $p = 2k - 1$, except parallel edges between $U_s$ and $W$ are harmlessly absorbed in $R$).
2. **(Forest-Hall Lower Bound for $A_{\ge 3}$):** For EVERY $a \in A_{\ge 3}$ with $N_G(a) \subseteq \bigcup_{j=0}^s U_j$,
   $$\sum_{b \in N_G(a)} (j(b) + 1) \ge p,$$
   where $j(b)$ is the unique index with $b \in U_{j(b)}$.

*Proof of Lemma D1a:*
For any vertex $b \in U_j$ ($0 \le j \le s$), pick a shortest path $P_b$ in $H_2$ from $b$ to a root $u(b) \in U_0$ of length $j$.
- **Uniqueness of parent & no intra-layer/parallel edges:**
  - If $b \in U_{j+1}$ ($j \le s - 1$) had two edges $e_1, e_2 \in A_2$ to $x, y \in U_j$ (allowing $x = y$ for parallel edges), let $F \subseteq T_{\le j}$ be the minimal forest union of $P_x$ and $P_y$ (inductively on $j$, $T_{\le j}$ is a forest rooted at $U_0$!). Let $c = |V(F) \cap U_0|$ be the number of components of $F$. Then $X := E(F) \cup \{\ell_u : u \in V(F) \cap U_0\} \cup \{e_1, e_2\} \subseteq A$ has pairwise disjoint parts ($A_2$ vs $A_1$), $|N_G(X)| \le |V(F)| + 1$, and $|X| = (|V(F)| - c) + c + 2 = |V(F)| + 2 > |N_G(X)|$. Since $|V(F)| \le 2(j + 1)$, we have $|X| \le 2j + 4 \le 2s + 2 \le p$ (for $p = 2k$: $2(k-1) + 2 = 2k = p$; for $p = 2k - 1$: $2(k-2) + 2 = 2k - 2 < p$), contradicting $p$-Hall!
  - If an edge $e = \{x, y\} \in A_2$ lay inside $U_j$ ($j \le k - 2$ for BOTH parities!), then $F = P_x \cup P_y$ gives $X := E(F) \cup \{\ell_u : u \in V(F) \cap U_0\} \cup \{e\}$ with $|X| = |V(F)| + 1 > |V(F)| \ge |N_G(X)|$ and $|X| \le 2(j + 1) + 1 = 2j + 3 \le 2k - 1 \le p$, contradicting $p$-Hall!
- **Forest-Hall bound for $a \in A_{\ge 3}$:** Since $T$ is a forest rooted at $U_0$, $F := \bigcup_{b \in N_G(a)} P_b \subseteq T$ is a subforest with $c = |V(F) \cap U_0|$ components, $|E(F)| = |V(F)| - c$, and $|V(F)| \le \sum_{b \in N_G(a)} (j(b) + 1)$. Then $X := E(F) \cup \{\ell_u : u \in V(F) \cap U_0\} \cup \{a\} \subseteq A$ has pairwise disjoint parts ($A_2, A_1, A_{\ge 3}$), $N_G(X) \subseteq V(F)$, and $|X| = |V(F)| + 1 > |N_G(X)|$. By $p$-Hall, $|X| \ge p + 1$, so $\sum_{b \in N_G(a)} (j(b) + 1) \ge |V(F)| \ge p$. $\square$

**Step 2 (Explicit Rational Layer Weights):**
Set $R := A \setminus (A_1 \cup T)$ and assign each $b \in B$ a weight $c(b) \in \mathbb{Q}_{>0}$:
- **Even $p = 2k$ ($k \ge 1$, $s = k - 1$):**
  $$c_j := \frac{(r - 1)^k - (r - 1)^{k - 1 - j}}{2((r - 1)^k - 1)} \quad (0 \le j \le k - 1), \qquad c_W := \frac{1}{2}.$$
- **Odd $p = 2k - 1$ ($k \ge 2$, $s = k - 2$):**
  $$c_j := \frac{(r - 1)^k - (r - 1)^{k - 1 - j}}{2(r - 1)^k - r} \quad (0 \le j \le k - 2), \qquad c_W := \frac{\rho(r, 2k - 1)}{r} = \frac{(r - 1)^k - 1}{2(r - 1)^k - r}.$$

**Step 3 (Exact Algebraic Identities — 4 Lines!):**
Let $q = r - 1 \ge 2$. Both weight tables satisfy:
1. **Exact Layer Balance:**
   - $1 + (r - 1) c_0 = \rho(r, p)$,
   - $1 - c_{j-1} + (r - 1) c_j = \rho(r, p)$ for $1 \le j \le s$,
   - $r c_W \le \rho(r, p)$ (equality for odd $p$, strict $\frac{r}{2} < \rho$ for even $p$).
2. **Forest-Hall Dominance ($c_j \ge \frac{j + 1}{p}$ for all $0 \le j \le s$):**
   - For even $p = 2k$: $\frac{q^k - q^{k - m}}{q^k - 1} \ge \frac{m}{k} \iff \frac{q^{k-m}-1}{k-m} \le \frac{q^k - 1}{k}$, immediate since $\frac{q^t - 1}{t} = \frac{q-1}{t}\sum_{i=0}^{t-1} q^i$ is the average of an increasing sequence!
   - For odd $p = 2k - 1$: $f(m) := \frac{q^k - q^{k-m}}{m}$ is decreasing in $m$ (since $m(q-1) + q \le q^{m+1}$ by induction on $m \ge 1$), so its minimum over $1 \le m \le k - 1$ is at $m = k - 1$, where $(2k - 1)(q^k - q) - (k - 1)(2q^k - q - 1) = (q - 1)\big(\sum_{i=0}^{k-1} q^i - k\big) \ge 0$!
3. **Hybrid Lower Bound:** $c_0 > \frac{q - 1}{2q} \ge \frac{1}{4}$ and $c_W \ge \frac{1}{2}$ in BOTH parities, hence $c_W + 2 c_0 > 1$!
4. **Boundary Compatibility:** For even $p$, $c_{k-1} = c_W = 1/2$; for odd $p$, $c_{k-2} + c_W = 1$ and $2 c_W > 1$.

**Step 4 (Final Summing — 3 Lines!):**
Summing the degree bounds $\deg_T^{\downarrow}(b) + \deg_R(b) \le r - 1$ (for $b \in U_0 \cup \dots \cup U_s$) and $\deg_R(b) \le r$ (for $b \in W$) weighted by $c(b)$, adding $|A_1| + |T| = \sum_{j=0}^s |U_j|$, and cancelling $\sum_{j=0}^{s-1} c_j |U_{j+1}|$:
$$|A_1| + |T| + \sum_{a \in R} \left(\sum_{b \in N_G(a)} c(b)\right) \le \rho(r, p) \cdot |B|.$$
Every $a \in R$ satisfies $\sum_{b \in N_G(a)} c(b) \ge 1$:
- If $a \in A_2 \setminus T$: by Lemma D1a, for even $p$ both endpoints lie in $U_{k-1} \cup W$ ($\frac{1}{2} + \frac{1}{2} = 1$); for odd $p$ either both lie in $W$ ($2 c_W > 1$) or one in $U_{k-2}$ and one in $W$ ($c_{k-2} + c_W = 1$).
- If $a \in A_{\ge 3}$ with all neighbors in $\bigcup_{j=0}^s U_j$: $\sum c(b) \ge \sum \frac{j(b) + 1}{p} \ge \frac{p}{p} = 1$.
- If $a \in A_{\ge 3}$ with $\ge 2$ neighbors in $W$: $\sum c(b) \ge 2 c_W \ge 1$.
- If $a \in A_{\ge 3}$ with $1$ neighbor in $W$ and $\ge 2$ in $\bigcup_{j=0}^s U_j$: $\sum c(b) \ge c_W + 2 c_0 > 1$.

Therefore $|A| = |A_1| + |T| + |R| \le \rho(r, p)\,|B|$. $\square$

### Sharpness Constructions (Realized as Explicit $r$-Uniform Hypergraphs in `p5_verify_exact.py`)
- $(r=3, p=1)$: $|B|=1, |A|=3$ ($\rho = 3$).
- $(r=3, p=2)$: $|B|=2, |A|=4$ ($\rho = 2$).
- $(r=3, p=3)$: $K_{3,2}$ + 3 leaves on $U_0$, $|B|=5, |A|=9$ ($\rho = 9/5$).
- $(r=3, p=4)$: 2 rooted depth-1 trees ($U_0=\{0,1\}, U_1=\{2,3,4,5\}$) + 4-cycle on $U_1$, $|B|=6, |A|=10$ ($\rho = 5/3$).
- $(r=3, p=5)$: 3 rooted depth-1 trees ($|U_0|=3, |U_1|=6$) joined to $|W|=4$ via the even-weight parity code $\{000, 011, 101, 110\}$ (no 4-cycles!), $|B|=13, |A|=21$ ($\rho = 21/13$).
- $(r=4, p=2)$: $|B|=2, |A|=5$ ($\rho = 5/2$); $(r=4, p=3)$: $K_{4,3}$ + 4 leaves, $|B|=7, |A|=16$ ($\rho = 16/7$).

### Cross-Target Bridges (Part D)
- **`Tuza` (3-Uniform Triangle Packing + `OrientedPackingDrops` Synergy):**
  1. Any $L$-locally optimal edge-disjoint triangle packing $M$ satisfies $\nu(G) \le \rho(3, L + 1)\,|M|$ (`3, 2, 9/5, 5/3, 21/13, 11/7, ... → 3/2`).
  2. Already at $L = 1$ (no 1-for-2 swap), EVERY private competitor pair of a center $I \in M$ must share an arc — the **exact** hypothesis powering `DATG.Core.OrientedPackingDrops.private_comp_unique_arc` and sub-packing drop covers ($\tau \le \frac{12}{5}|M|$ universally, $\tau \le 2|M|$ on 2-colorable free packings)!
- **`BT` (Bermond–Thomassen Short Directed-Cycle Packing):** For any digraph $D$ and cycle-length cutoff $r \ge 3$, every $L$-locally optimal vertex-disjoint directed $(\le r)$-cycle packing satisfies $\nu_{\text{cyc}}^{\le r}(D) \le \rho(r, L + 1)\,|M|$ (verified on Paley tournament $QR_7$ for $r = 3$ and circulant $C_8(1, 2)$ for $r = 4$).

---

## Lean 4.35.0 Blueprint for `cloud_core_v7/lean/IterativeRoundingDiscrepancy.lean`

### Imports & Axiom Discipline
```lean
import DATG.Core.TotalUnimodularity
import DATG.Core.LucchesiYounger
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
```
- **Axioms:** strictly `[propext, Classical.choice, Quot.sound]` (`0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom axioms).
- **Zero heavy measure theory or calculus:** Pipage convexity is algebraic (`IsPairConcave` / `IsPairConvex`); randomized pipage returns a finite `List ( (V → ℝ) × ℝ )` (or `Finsupp`) probability distribution; Hurkens–Schrijver uses pure `Finset` BFS distance layers + rational algebra!

### Section-by-Section Lean 4.35.0 API & Proof Blueprint

#### Section 1: Beck–Fiala Linear-Algebraic Discrepancy (`Part A`)
```lean
namespace DATG.Core.IterativeRoundingDiscrepancy

open scoped BigOperators Classical
open DATG.Core.TotalUnimodularity

/-- Floating coordinates of `x ∈ [0, 1]^V`. -/
noncomputable def floatingSet {V : Type*} [Fintype V] (x : V → ℝ) : Finset V :=
  Finset.univ.filter fun v => 0 < x v ∧ x v < 1

/-- Core finrank kernel existence lemma: any linear map `(F → ℝ) →ₗ[ℝ] (B → ℝ)` with
`B.card < F.card` has a nonzero kernel vector. -/
lemma exists_ne_zero_ker_of_card_lt {α β : Type*} [Fintype α] [Fintype β]
    (T : (α → ℝ) →ₗ[ℝ] (β → ℝ)) (hcard : Fintype.card β < Fintype.card α) :
    ∃ d : α → ℝ, d ≠ 0 ∧ T d = 0 := by
  -- Proof: `LinearMap.finrank_range_add_finrank_ker T`,
  -- `Submodule.finrank_le (LinearMap.range T)`, `Module.finrank_pi_fintype ℝ`,
  -- giving `0 < Module.finrank ℝ (LinearMap.ker T)`, then `Submodule.exists_mem_ne_zero_of_ne_bot`.
  ...

/-- **Theorem A1 (`matrix_beck_fiala_rounding`)**: Sign-guided column-sparse Matrix Beck–Fiala. -/
theorem matrix_beck_fiala_rounding {V I : Type*} [Fintype V] [Fintype I]
    (A : I → V → ℝ) (Δ : ℕ)
    (hdeg : ∀ v : V, (Finset.univ.filter fun i : I => A i v ≠ 0).card ≤ Δ)
    (x₀ : V → ℝ) (hx₀ : ∀ v, 0 ≤ x₀ v ∧ x₀ v ≤ 1) (c : V → ℝ) :
    ∃ χ : V → ℝ, (∀ v, χ v = 0 ∨ χ v = 1) ∧
      (∑ v, c v * χ v ≤ ∑ v, c v * x₀ v) ∧
      (∀ i : I, ∀ M : ℝ, (∀ v, |A i v| ≤ M) →
        (∑ v, A i v * (χ v - x₀ v) = 0) ∨
        |∑ v, A i v * (χ v - x₀ v)| < (Δ : ℝ) * M) := by
  -- Strong induction on `n = (floatingSet x).card` (`Nat.strong_induction_on`).
  -- Double count incidences via `Finset.sum_comm` & `Finset.card_filter`.
  -- Extract `d ∈ ker T`, negate if `0 < ∑ c v * d v`, compute `t₊ = Finset.inf' ...`.
  ...

/-- **Corollary A1a (`beck_fiala_hypergraph_rounding`, `beck_fiala_pm_one`)**:
Hypergraph `[0, 1]`-rounding (`< Δ`, `≤ Δ - 1` for integer sums) and classical `{-1, +1}`
discrepancy `≤ 2 * Δ - 1`. -/
theorem beck_fiala_pm_one {V E : Type*} [Fintype V] [Fintype E]
    (H : E → Finset V) (Δ : ℕ) (hΔ : 1 ≤ Δ)
    (hdeg : ∀ v : V, (Finset.univ.filter fun e : E => v ∈ H e).card ≤ Δ) :
    ∃ σ : V → ℤ, (∀ v, σ v = -1 ∨ σ v = 1) ∧
      (Finset.univ.filter fun v => σ v = 1).card * 2 ≤ Fintype.card V ∧
      ∀ e : E, |∑ v ∈ H e, σ v| ≤ 2 * (Δ : ℤ) - 1 := ...

/-- **Theorem A2 (`multicolor_beck_fiala_rounding`)**: Exact `< 2Δ - 1` multicolor rounding
using the rank-deficiency functional `Λ(y) = ∑ B y - Δ * ∑ V_frac y`. -/
theorem multicolor_beck_fiala_rounding {V E : Type*} [Fintype V] [Fintype E]
    (H : E → Finset V) (Δ k : ℕ) (hΔ : 1 ≤ Δ) (hk : 2 ≤ k)
    (hdeg : ∀ v : V, (Finset.univ.filter fun e : E => v ∈ H e).card ≤ Δ)
    (x₀ : V → Fin k → ℝ)
    (hx₀_box : ∀ v c, 0 ≤ x₀ v c ∧ x₀ v c ≤ 1)
    (hx₀_sum : ∀ v, ∑ c : Fin k, x₀ v c = 1)
    (w : V → Fin k → ℝ) :
    ∃ χ : V → Fin k,
      (∑ v, w v (χ v) ≤ ∑ v, ∑ c, w v c * x₀ v c) ∧
      ∀ e : E, ∀ c : Fin k,
        |∑ v ∈ H e, ((if χ v = c then (1 : ℝ) else 0) - x₀ v c)| < (2 * Δ - 1 : ℝ) := by
  -- In Case 2 (`|V_frac| + |B| = |F|`), construct `Λ : (V_frac ⊕ B → ℝ) →ₗ[ℝ] ℝ`,
  -- prove `LinearMap.range T ≤ LinearMap.ker Λ` and `Λ ≠ 0`, yielding
  -- `finrank (range T) ≤ finrank (ker Λ) = |F| - 1 < |F|`.
  ...

/-- Cross-target corollaries (`NL`, `Woodall`, `ES`, `Tuza`): -/
theorem beck_fiala_property_B_of_girth {V E : Type*} [Fintype V] [Fintype E]
    (H : E → Finset V) (Δ : ℕ) (hΔ : 1 ≤ Δ)
    (hdeg : ∀ v, (Finset.univ.filter fun e => v ∈ H e).card ≤ Δ)
    (hgirth : ∀ e, 2 * Δ ≤ (H e).card) :
    ∃ χ : V → Bool, ∀ e : E, (∃ u ∈ H e, χ u = true) ∧ (∃ v ∈ H e, χ v = false) := ...

theorem beck_fiala_k_disjoint_transversals {V E : Type*} [Fintype V] [Fintype E]
    (H : E → Finset V) (Δ k : ℕ) (hΔ : 1 ≤ Δ) (hk : 2 ≤ k)
    (hdeg : ∀ v, (Finset.univ.filter fun e => v ∈ H e).card ≤ Δ)
    (hsize : ∀ e, k * (2 * Δ - 1) ≤ (H e).card) :
    ∃ χ : V → Fin k, ∀ c : Fin k, ∀ e : E, ∃ v ∈ H e, χ v = c := ...
```

#### Section 2: Iterative LP Rounding — Basic Sparsity, Laminar Size, Jain `1/2`, Singh–Lau `+1`/`+(r-1)` (`Part B`)
```lean
/-- **Theorem B1 (`basic_solution_sparsity_double_count`)**:
If `|F| ≤ |L|`, every variable appears in `≤ d` constraints of `L`, and every constraint
of `L` has fractional support `≥ k`, then `k * |F| ≤ d * |F|`. -/
theorem basic_solution_sparsity_double_count {E I : Type*} [DecidableEq E] [DecidableEq I]
    (A : I → E → ℝ) (F : Finset E) (L : Finset I) (k d : ℕ)
    (hcard : F.card ≤ L.card)
    (hrow : ∀ i ∈ L, k ≤ (F.filter fun e => A i e ≠ 0).card)
    (hcol : ∀ e ∈ F, (L.filter fun i => A i e ≠ 0).card ≤ d) :
    k * F.card ≤ d * F.card := ...

/-- **Theorem B2 (`laminar_card_le_two_mul_union_sub_maximal`)**:
Exact sharp bound `|ℒ| ≤ 2 * |⋃ ℒ| - |max(ℒ)|` for every laminar family of nonempty sets. -/
theorem laminar_card_le_two_mul_union_sub_maximal {V : Type*} [DecidableEq V]
    (ℒ : Finset (Finset V)) (hlam : IsLaminar ℒ) (hne : ∀ S ∈ ℒ, S.Nonempty) :
    ℒ.card + (ℒ.filter fun M => ∀ T ∈ ℒ, M ⊆ T → T = M).card ≤ 2 * (ℒ.biUnion id).card := ...

/-- **Theorem B3 (`jain_laminar_cut_half_theorem`)**:
5-line algebraic token-charging proof of Jain (2001): any linearly independent laminar tight
cut basis with `|ℒ| = |E| > 0` and integer `f(S) ≥ 1` has `∃ e, 1/2 ≤ x* e`. -/
theorem jain_laminar_cut_half_theorem {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (u v : E → V) (hloop : ∀ e, u e ≠ v e)
    (ℒ : Finset (Finset V)) (hlam : IsLaminar ℒ)
    (hcard : ℒ.card = Fintype.card E) (hpos : 0 < Fintype.card E)
    (x : E → ℝ) (hx : ∀ e, 0 < x e ∧ x e < 1)
    (f : Finset V → ℤ) (hf_pos : ∀ S ∈ ℒ, 1 ≤ f S)
    (htight : ∀ S ∈ ℒ, ∑ e : E, (if (u e ∈ S) ≠ (v e ∈ S) then x e else 0) = (f S : ℝ))
    (hindep : LinearIndependent ℝ
      (fun S : {S : Finset V // S ∈ ℒ} => fun e : E =>
        if (u e ∈ S.1) ≠ (v e ∈ S.1) then (1 : ℝ) else 0)) :
    ∃ e : E, (1 / 2 : ℝ) ≤ x e := ...

/-- **Theorem B4 (`singh_lau_r_uniform_token_charging`)**:
8-line algebraic token-charging proof of Singh–Lau (2007) at `r = 2` (`+1`) and general
`r`-bounded hypergraphs (`+(r - 1)`). -/
theorem singh_lau_r_uniform_token_charging {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (edge : E → Finset V) (r : ℕ) (hr : 2 ≤ r)
    (hsize : ∀ e, (edge e).card ≤ r)
    (ℒ : Finset (Finset V)) (hlam : IsLaminar ℒ) (W : Finset V)
    (hcard : Fintype.card E = ℒ.card + W.card) (hpos : 0 < Fintype.card E)
    (x : E → ℝ) (hx : ∀ e, 0 < x e ∧ x e < 1)
    (f : Finset V → ℤ) (B : V → ℤ)
    (htightL : ∀ S ∈ ℒ, ∑ e : E, (if edge e ⊆ S then x e else 0) = (f S : ℝ))
    (htightW : ∀ v ∈ W, ∑ e : E, (if v ∈ edge e then x e else 0) = (B v : ℝ))
    (hindep : LinearIndependent ℝ (Sum.elim
      (fun S : {S // S ∈ ℒ} => fun e : E => if edge e ⊆ S.1 then (1 : ℝ) else 0)
      (fun v : {v // v ∈ W} => fun e : E => if v.1 ∈ edge e then (1 : ℝ) else 0))) :
    ∃ v ∈ W, ((Finset.univ.filter fun e : E => v ∈ edge e).card : ℤ) ≤ B v + r - 1 := ...
```

#### Section 3: Negatively-Correlated Pipage / Pair-Swap Rounding (`Part C`)
```lean
/-- Pure algebraic pair-concavity on a partition block family (zero calculus). -/
def IsPairConcaveOn {V : Type*} [DecidableEq V]
    (blocks : Finset (Finset V)) (Φ : (V → ℝ) → ℝ) : Prop :=
  ∀ x : V → ℝ, (∀ v, 0 ≤ x v ∧ x v ≤ 1) →
  ∀ B ∈ blocks, ∀ u ∈ B, ∀ v ∈ B, u ≠ v →
  ∀ t₁ t₂ : ℝ, 0 < t₁ → 0 < t₂ →
    (∀ w, 0 ≤ (x + t₁ • (Pi.single u 1 - Pi.single v 1)) w ∧
          (x + t₁ • (Pi.single u 1 - Pi.single v 1)) w ≤ 1) →
    (∀ w, 0 ≤ (x - t₂ • (Pi.single u 1 - Pi.single v 1)) w ∧
          (x - t₂ • (Pi.single u 1 - Pi.single v 1)) w ≤ 1) →
    t₂ * Φ (x + t₁ • (Pi.single u 1 - Pi.single v 1)) +
    t₁ * Φ (x - t₂ • (Pi.single u 1 - Pi.single v 1)) ≤ (t₁ + t₂) * Φ x

/-- **Theorem C1 (`pipage_partition_deterministic`)**:
Deterministic pair-swap rounding preserves all exact block cardinalities and satisfies
`Φ χ ≤ Φ x₀` for every pair-concave objective `Φ`. -/
theorem pipage_partition_deterministic {V : Type*} [Fintype V] [DecidableEq V]
    (blocks : Finset (Finset V)) (hdisj : (blocks : Set (Finset V)).PairwiseDisjoint id)
    (hcover : blocks.biUnion id = Finset.univ)
    (k : Finset V → ℕ) (x₀ : V → ℝ) (hx₀ : ∀ v, 0 ≤ x₀ v ∧ x₀ v ≤ 1)
    (hsum : ∀ B ∈ blocks, ∑ v ∈ B, x₀ v = (k B : ℝ))
    (Φ : (V → ℝ) → ℝ) (hΦ : IsPairConcaveOn blocks Φ) :
    ∃ χ : V → ℝ, (∀ v, χ v = 0 ∨ χ v = 1) ∧
      (∀ B ∈ blocks, ∑ v ∈ B, χ v = (k B : ℝ)) ∧ Φ χ ≤ Φ x₀ := ...

/-- **Theorem C2 (`pipage_randomized_negative_dependence`)**:
Finite-support randomized pair-swap distribution `μ : List ((V → ℝ) × ℝ)` with exact
marginals, exact block sums, two-sided negative cylinder dependence on all `S : Finset V`,
and pure-polynomial MGF domination `E_μ[∏ (1 + z v * χ v)] ≤ ∏ (1 + z v * x₀ v)`. -/
theorem pipage_randomized_negative_dependence {V : Type*} [Fintype V] [DecidableEq V]
    (blocks : Finset (Finset V)) (hdisj : (blocks : Set (Finset V)).PairwiseDisjoint id)
    (hcover : blocks.biUnion id = Finset.univ)
    (k : Finset V → ℕ) (x₀ : V → ℝ) (hx₀ : ∀ v, 0 ≤ x₀ v ∧ x₀ v ≤ 1)
    (hsum : ∀ B ∈ blocks, ∑ v ∈ B, x₀ v = (k B : ℝ)) :
    ∃ μ : List ((V → ℝ) × ℝ),
      (∀ p ∈ μ, 0 ≤ p.2 ∧ (∀ v, p.1 v = 0 ∨ p.1 v = 1) ∧
        (∀ B ∈ blocks, ∑ v ∈ B, p.1 v = (k B : ℝ))) ∧
      (μ.map Prod.snd).sum = 1 ∧
      (∀ v, (μ.map fun p => p.2 * p.1 v).sum = x₀ v) ∧
      (∀ z : V → ℝ, (∀ v, 0 ≤ z v) ∨ (∀ v, z v ≤ 0) →
        (μ.map fun p => p.2 * ∏ v, (1 + z v * p.1 v)).sum ≤ ∏ v, (1 + z v * x₀ v)) := ...
```
*(Notice: specializing `z v = -1` on `S` and `0` outside `S` gives lower negative cylinder dependence $\mathbb{P}[\forall v \in S, \chi(v) = 0] \le \prod_{v \in S}(1 - x_0(v))$; specializing `z v = t → +∞` via comparing top-degree coefficients OR proving `∏_{v ∈ S} x_v` directly via the exact same 1-step induction gives upper negative cylinder dependence $\mathbb{P}[\forall v \in S, \chi(v) = 1] \le \prod_{v \in S} x_0(v)$!)*

#### Section 4: Depth-`L` Hypergraph Augmentation — All-`r`, All-`L` Hurkens–Schrijver (`Part D`)
```lean
/-- Exact Hurkens–Schrijver packing ratio `ρ(r, p)` as a rational/real number (`r ≥ 3, p ≥ 1`). -/
noncomputable def hurkensSchrijverRho (r p : ℕ) : ℝ :=
  if p % 2 = 1 then
    let k := (p + 1) / 2
    ((r : ℝ) * ((r - 1 : ℝ) ^ k) - r) / (2 * ((r - 1 : ℝ) ^ k) - r)
  else
    let k := p / 2
    ((r : ℝ) * ((r - 1 : ℝ) ^ k) - 2) / (2 * ((r - 1 : ℝ) ^ k) - 2)

/-- **Theorem D1 (`hurkens_schrijver_bipartite_bound`)**:
Pure elementary BFS distance-layer dual-weight proof for ALL `r ≥ 3` and ALL `p ≥ 1`. -/
theorem hurkens_schrijver_bipartite_bound {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (adj : A → B → Prop) (r p : ℕ) (hr : 3 ≤ r) (hp : 1 ≤ p)
    (hdegB : ∀ b : B, (Finset.univ.filter fun a => adj a b).card ≤ r)
    (hHall : ∀ X : Finset A, X.card ≤ p →
      X.card ≤ (Finset.univ.filter fun b : B => ∃ a ∈ X, adj a b).card) :
    (Fintype.card A : ℝ) ≤ hurkensSchrijverRho r p * (Fintype.card B : ℝ) := by
  -- 1. Handle p = 1 directly by edge double-counting.
  -- 2. For p ≥ 2, define A₁, A₂, A≥₃, U₀ = N_G(A₁), and recursive BFS layers
  --    `layer : ℕ → Finset B` in `H₂ = (B, A₂)` up to horizon `s` (`k-1` even, `k-2` odd).
  -- 3. Prove `DisjointTreeForest` by induction on `j ≤ s`: parent uniqueness + no intra-layer
  --    edges for `j ≤ k - 2`, giving a rooted forest `T` of size `∑_{j=1}^s |U_j|` and
  --    Forest-Hall bound `∑_{b ∈ N(a)} (j(b) + 1) ≥ p` for `a ∈ A≥₃` inside `⋃ U_j`.
  -- 4. Substitute explicit closed-form layer weights `c_j, c_W` and sum `hdegB` via `Finset.sum_comm`.
  ...

/-- **Corollary D2 (`hurkens_schrijver_hypergraph_packing`)**:
Direct specialization to any `r`-bounded hypergraph `H` and any `L`-locally optimal packing `M`. -/
theorem hurkens_schrijver_hypergraph_packing {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (edge : E → Finset V) (r L : ℕ) (hr : 3 ≤ r)
    (hsize : ∀ e, (edge e).card ≤ r)
    (M Mstar : Finset E)
    (hM : (M : Set E).PairwiseDisjoint edge)
    (hMstar : (Mstar : Set E).PairwiseDisjoint edge)
    (hLocOpt : ∀ X : Finset E, (X : Set E).PairwiseDisjoint edge → X.card ≤ L + 1 →
      X.card ≤ (M.filter fun e => ∃ f ∈ X, ¬Disjoint (edge e) (edge f)).card) :
    (Mstar.card : ℝ) ≤ hurkensSchrijverRho r (L + 1) * (M.card : ℝ) := ...
```

---

## Exact Zero-Float Verification Summary (`cloud_core_v7/scripts/p5_verify_exact.py`)

Command executed:
```bash
python3 -u -B -W error tools/audit_zero_float.py cloud_core_v7/scripts/p5_verify_exact.py
```
Result:
- **`[AST PASS]`** `17713` AST nodes, `0` floats, `0` `/`, stdlib-only.
- **`[RUN PASS]`** exit `0`, `0` warnings, `0` `__pycache__`.
- **Suite A (Beck–Fiala):** Exact `K_3` sharpness (`err = 1 = Δ - 1`), Fano `PG(2,2)` (`Δ = 3`), cyclic-window `Cyc12` (`Δ = 5`), signed `{-1,0,+1}` matrix (`Δ = 4`), Multicolor `< 2Δ - 1` explicitly triggering Case-2 rank-deficiency functional $\Lambda$ (`hits = 1 + 3`), plus `NL` non-monochromatic 2-coloring, `Woodall` $k=3$ disjoint transversals, `ES` $|S| \le n/2$ closed-in-neighborhood hitting, and `Tuza` zero-cost-loss exact cover rounding.
- **Suite B (Iterative LP Rounding):** Basic-solution sparsity, exhaustive laminar bound $|\mathcal{L}| \le 2|\bigcup \mathcal{L}| - c(\mathcal{L}) \le 2|V| - 1$ for $n = 1..4$ + binary tree $n = 16$ (`31`), Jain 5-line token identity on $K_3$, rank-6 bowtie, and non-uniform `{1/4, 1/2}` $K_4$ + exact-Simplex Jain iterative rounding (`int = 4 ≤ 2 * LP = 5`), full Singh–Lau Additive-`+1` BDST iterative rounding on the fractional 6-vertex Net Graph (`LP = 1/2`, tree cost `0 ≤ 1/2`, max degree `3 ≤ 2 + 1`), exact $K_4$ linear dependence, `r = 3` Singh–Lau additive-`+2` (`Tuza` bridge), and laminar directed-cut integrality (`Woodall` bridge).
- **Suite C (Pipage Rounding):** Exact quadratic swap identity, deterministic pipage on `Tuza` $K_5$ triangle-miss (`54/25 -> 0` recovering a 4-edge transversal), `NL` balanced 4–4 acyclic 2-coloring (`3/4 -> 0`), `ES` conflict-edge minimization, exact bipartite even-cycle pipage, and full-support rational randomized pipage (`|supp| = 9`, ALL 64 subsets certified for two-sided negative cylinder dependence with `48/48` strict beats, plus pure-polynomial MGF domination on both signs).
- **Suite D (Depth-`L` Hypergraph Augmentation):** Complete layer-weight algebra verified in exact `Fraction` for all $r \in \{3..7\}, p \in \{1..12\}$; exhaustive $p$-Hall & explicit $r$-uniform hypergraph sharpness realizations hitting exact equality at `(3,1)=3`, `(3,2)=2`, `(3,3)=9/5`, `(3,4)=5/3`, `(3,5)=21/13` (13-vertex parity-code realization), `(4,2)=5/2`, `(4,3)=16/7`; explicit BFS layer-weight proof check on a mixed $A_1 \cup A_2 \cup A_3$ graph; and real $L$-local-search execution on `Tuza` ($K_6$ $\nu = 4$, Paley $QR_7$ $\nu = 7$ + $L=1$ private-competitor arc-uniqueness bridge to `OrientedPackingDrops`) and `BT` ($QR_7$ $\nu_{C_3} = 2$, circulant $C_8(1,2)$ $\nu_{C_{\le 4}} = 2$).
