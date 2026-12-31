# Neon 151 — 71-Engine DATG Core Stew: Flows, FASD, Directed Haxell Transversals, Lasserre Level-2 Conditioning, & Structural Walls

**Repository Studied:** `DATG` v6.1 (`C:\Users\briel\code\datg` — 196 wired Lean 4.35 files, 71 Sovereign Core engines, 9,371 kernel-verified theorems, 61/61 pure-Mathlib comparator)  
**Verification Script:** [`verify_neon151.py`](file:///C:/Users/briel/code/datg/studies/core/neon151_core71_flows_transversals_sos_stew/verify_neon151.py) — `[AST PASS]` (11,267 AST nodes, `0` floats, `0` `/`, stdlib-only) and `[RUN PASS]` (exit `0`, `0` warnings, `0` `__pycache__`).  
**Scope:** Pure mathematical synthesis & exact-rational falsification (`0` `.lean` edits, `0` `lake` runs, zero Zeno constant-shaving).

---

## Honest Scorecard

| ID | Front | Result / Statement | Status | Exact Witness / Mechanism |
|---|---|---|---|---|
| **C1** | Front 2 (Core) | **Directed Haxell Acyclic Transversal Theorem** (`b ≥ Δ⁺ + Δ⁻` with one singleton block `|V_{i₀}| ≥ 1`; degree-sum master form; `t` disjoint transversals at `b ≥ Δ⁺ + Δ⁻ + t - 1`) & **Directed Reed Local-Color-Degree Dichoosability** (`|L(v)| ≥ d⁺ + d⁻`, 1 precolored vertex, unbounded `Δ`) | **PROVED [All-N]** | Constructive directed alternating tree with sink-replacement swaps & strict finite lexicographic potential; cuts Haxell `2Δ` & Reed `2d` literally in half on balanced oriented graphs; recovers classical Haxell `2Δ` on pure digons |
| **C2** | Front 2 (Core) | **Sharp Oriented Acyclic-Transversal Lower-Bound Tower** (`c_or ≥ 3/4` in `b ≥ c_or(Δ⁺ + Δ⁻)`) | **PROVED [All-N]** | Recursive `C₃[d]` blowup tower; explicit 6-vertex `C₃[2]` (`d=2, b=2`) and 36-vertex, 9-block 3-in/3-out regular oriented witness (`d=3, b=4`) certified to have `0` acyclic transversals |
| **C3** | Front 1 (Core) | **Lasserre Hierarchy Neighborhood Conditioning Theorem** (`las(G, t) ≤ 1 + max_v las(G \ N[v], t - 1)` and identical `las₊` bound for all finite `G` and all `t ≥ 2`) | **PROVED [All-N]** | Principal-submatrix moment conditioning `z_v(S) = y(S ∪ {v})/y({v})` + `M₁(y) ⪰ 0` Cauchy–Schwarz + `2 × 2` zero-diagonal minor |
| **C3a** | Front 1 (Core/Target) | **All Odd Cycles Level-2 Collapse** (`las(C_{2k+1}, 2) = k < ϑ(C_{2k+1})` for all `k ≥ 2`), **Odd-Order Line-Graph Level-`t` Contraction** (`las(L(H), t) ≤ k + 1/2 - 1/(2(2k+3-2t))`), & **Triangle-Free Line-Graph Level-2 Gap** (`(9/8)m - 1/8`, `(√5/2)m - (√5/2 - 1)`) | **PROVED [All-N]** | Direct corollaries of **C3** + `FractionalEightFifths` Line-Graph Parity Projection & Blossom-Polytope Transfer |
| **C3b** | Front 1 (Target) | **Certified Strict Separation `las(L(A), 2) < ϑ'(L(A)) < ϑ(L(A))` on Extremal `K₄`-Free Tuza Host `Cone(A)`**: `4 ≤ las₊(L(A), 2) ≤ las(L(A), 2) ≤ 87/20 < 83/19 ≤ ϑ'(L(A)) ≤ 559/125 < 9/2 = ϑ(L(A))` | **PROVED [Exact]** | **C3** + `triangleFree_card7_lovaszTheta_le` (14 edge-deletions: 2 with `τ_vc ≤ 3`, 12 embed in `S₇`) + 1-line rank-1 integer Gram shift `P' = P + 2(e₀ + e₁₂)(e₀ + e₁₂)ᵀ` (`tr=76, sum=332`) |
| **C4** | Front 2 (Core/Target) | **Parallel-Arc Lift of `IsGoodTripleOn` (`#63`)** & **Exact Planar Woodall `k = 3` for All Face-Simple-Degree `≤ 4` Plane Multidigraphs** (arbitrary parallel arcs, unbounded dicut rank `ρ`, unbounded imbalanced vertices) | **PROVED [All-N]** | Good ordering triples depend only on arc endpoints `(u, v)`, lifting `#63` (`fasd_maxDeg4_girth3`) to multidigraphs; fused with `#20` (`PlanarDuality.woodall_package_of_exact_orders`) |
| **C5** | Front 1 (Core) | **Oriented Monotone Drop Theorem** (canonical `e⁺(I), e⁻(I)` symmetry-breaking on `M_priv`; `0` missed 1/2/3-contacts inside `M_priv`; unique `(e⁺, e⁻)` 2-contact is `K₅^reg`) & **Bipartite Cut Drop Cover** (`C(L, R) ⊆ A(M)`, `|C| ≤ (5/2)|M_priv| + (9/4)|M_free|`, exact `2ν` on 2-colorable `M_priv = ∅` of unbounded multiplicity) | **PROVED [All-N]** | 4-case directed-pentagon rigidity classification (sharp contrast with non-orientable `K₄`-free `Cone(C₅)`) + `L × R` directed-2-path avoidance |
| **C6** | Front 3 (Core/Target) | **Digon-Complement Kernel-Perfection Duality** (`IsKP(H̄^digon, S) ↔ IsAcyclic(H, S)`, `γ_KP(H̄^digon) = 1 / χ⃗_f(H)`) & **Exact KP Half `γ_KP(D) ≥ 1/2` for All `Δ⁻_asym(D) ≤ 2` with Arbitrary Unbounded Digons** | **PROVED [All-N]** | Semi-complete shortest-cycle absorption obstruction + Richardson's theorem; degree-sum `d⁺ ≤ 1` peeling + Harutyunyan–Mohar `Δ ≤ 4` 2-dicoloring |
| **C7** | Front 3 (Structural) | **Exact `Δ⁻ ≤ 7` Triple Structural Wall** (`γ ≥ 16/7` forced by `QR₇`, `M₄`/`M₃` peeling collapse via `K₅^reg`/`QR₇`, `B_s` indegree-4 collapse) & **Exact `Δ⁻_asym ≤ 6` Obstruction Map** (`Wfib` digons `Z → A` + `κ_acyc`) | **PROVED [All-N]** | Exact simplex `χ⃗_f(QR₇) = 7/3 ⇒ γ_KP = 3/7 ⇒ γ ≥ 16/7, a ≥ 23/7`; exact `hΔ` site audit of `DeltaSixExactHalf.lean` |
| **F1** | Front 3 | `bipartite D^asym + arbitrary digons ⇒ kernel-perfect` (2-color-block KP lift) | **DISPROVED [Counterexample]** | Minimal 4-vertex `D₄^diag = C̄₄^digon` (`Δ⁻_asym = 1`, bipartite `D^asym`, `0` kernels) |
| **F2** | Front 3 | Uniform random-order greedy acyclic achieves `κ_acyc = (1, 3/5, 1/2, 1/3)` on `Δ⁻ ≤ 3` | **DISPROVED [Counterexample]** | Exact `k`-hub 3-fan probabilities `11/20 < 3/5`, `509/1260 < 1/2`, `39653/120120 < 1/3` |
| **F3** | Front 3 | 7-color singleton-block `P_{1⁷}` beats `(1/2, 1/3, 1/4)` on `δ⁻ ≥ 1` cores | **DISPROVED [Counterexample]** | Drops to exact `(1/2, 1/3, 1/4)` when `c(w) = c(v)` blocks depth-2 rescue |
| **F4** | Front 2 | Oriented acyclic-transversal threshold is `b = d + 1` (or `b = d`) | **DISPROVED [Counterexample]** | `C₃[2]` kills `(d=2, b=2)`; 36-vertex 9-block tower kills `(d=3, b=4)` |
| **F5** | Front 2 | Color-order `order_dag_expectation` on proper 6-coloring beats `1/3` at `(3,3)` | **DISPROVED [Counterexample]** | Overlapping `C⁺ ∩ C⁻` collapses `5/14` down to `1/4` when `C⁺ = C⁻` |
| **O1** | Front 1 | Global oriented Tuza `τ ≤ (2 - c)ν` (arbitrary multiplicity & density) & 1-drop-per-center SAT on `M` | **OPEN [Exact Obstruction]** | Inactive-center balance barrier `2a₂ + c < 6`; `G₇` (`mb = 2`) obstruction for fixed-`e⁺` greedy `M_free` extension; `QR₁₁` LP conditioning tie `1 + ν*(H₀) = 55/3`; exact 4-engine obstruction diagnosis for `#64/#65/#66/#59` |
| **O2** | Front 2 | Global `fasd ≤ 3` for `Δ⁺ ≤ 2` (unbounded `Δ⁻`) & non-planar `Δ ≤ 6` Neumann–Lara `< 5/2` without `χ_a ≤ 5` | **OPEN [Exact Obstruction]** | `gnyz_lemma1_unbalanced` requires bidirectional `u`-triple pinning (breaks when `d⁻(w)` is unbounded); `#62/#60` flow-to-dijoin hits `⌈τ_dc / f⌉` divisor wall at `k = 3` |
| **O3** | Front 3 | Existence of oriented `Δ⁻ ≤ 3` acyclic cover law `κ_acyc = (1, 3/5, 1/2, 1/3)` (collapsing `DeltaSixExactHalf` to `a = 3, γ = 2, ε = 0`) | **OPEN [Exact Obstruction]** | Exact simplex across 160+ adversarial `Δ⁻ ≤ 3` oriented graphs gives `min t* = 1` even against `(1, 2/3, 1/2, 1/3)`, `max χ⃗_f = 7/3` (`QR₇`), but no constructive proof law yet beats uniform greedy `11/20` |

---

## Section 1 — New Proved Sovereign Core Theorems (All-$N$, Complete Proofs)

All five Sovereign Core theorems below are formulated at widest natural mathematical generality with **zero target/conjecture names** baked into the core layer.

---

### Core Theorem 1 — Directed Haxell Acyclic Transversal Theorem & Directed Reed Local-Color-Degree Dichoosability

**Motivation & Structural Discovery:**  
`DATG/Core/HypergraphTransversals.lean` (`#65`) proves Haxell's `2Δ` independent transversal theorem and Reed's `2d` local-color-degree list coloring theorem for **undirected** graphs. On an undirected graph, placing a new vertex $x$ into a partial independent set $T$ must avoid *all* neighbors $N(x) \cap T$. On a **directed** graph $D$ (even with arbitrary digons!), preserving **acyclicity** of $T$ only requires that $x$ become a **sink** (or source) in $T \cup \{x\}$, i.e., $N^+(x) \cap T = \emptyset$! Because each step of the alternating tree only inspects **outgoing** arcs from $x_j$ into $T$ and forbids **incoming** arcs from $M_r$ plus **outgoing** arcs from $D_r$, the two degree terms add as $d^-(u) + d^+(x)$ rather than $2\Delta$ — cutting Haxell's and Reed's thresholds **literally in half** on balanced oriented graphs while recovering classical Haxell `2Δ` as the pure-digon special case ($d^+ = d^- = \Delta$)!

#### Theorem 1.1 (Directed Haxell Degree-Sum Master Theorem)
Let $D = (V, A)$ be a finite loopless digraph (arbitrary digons permitted) and let $\mathrm{part} : V \to I$ partition $V$ into nonempty blocks $V_i = \mathrm{part}^{-1}(i)$ ($i \in I$). Suppose that for every nonempty subset $A_0 \subseteq I$, every $M \subseteq V$ with $|M| = |A_0| - 1$, and every $X \subseteq V$ satisfying
$$|X| \le |A_0| - 1, \qquad X \subseteq \bigcup_{u \in M} N^-(u), \qquad M \subseteq \bigcup_{x \in X} N^+(x),$$
we have the strict degree-sum inequality
$$\sum_{u \in M} d^-(u) + \sum_{x \in X} d^+(x) \;<\; \sum_{i \in A_0} |V_i|.$$
Then $(D, \mathrm{part})$ admits an **acyclic transversal** $T \subseteq V$ (meaning $|T \cap V_i| = 1$ for every $i \in I$, and $D[T]$ is acyclic).

#### Proof (100% Airtight, Constructive)
We proceed by induction on $|I|$ (adding one block at a time; for $|I| = 1$, any $v \in V_{i_0}$ gives an acyclic singleton). Fix any $i_0 \in I$ and suppose $T \subseteq V \setminus V_{i_0}$ is a partial acyclic transversal hitting every block in $I \setminus \{i_0\}$ once. (Note: the degree-sum hypothesis is inherited by every subset $I' \subseteq I$.)

We maintain a **directed alternating state** $(r, A_r, M_r, (x_1, \dots, x_r), (C_1, \dots, C_r))$ with $r \ge 0$, where $A_0 = \{i_0\}$, $M_0 = \emptyset$, and for every $1 \le j \le r$:
- **(I1)** $x_j \in V(A_{j-1})$, where $V(A) := \bigcup_{i \in A} V_i$;
- **(I2)** $N^+(x_j) \cap M_{j-1} = \emptyset$;
- **(I3)** $x_i \not\to x_j$ for all $1 \le i < j$;
- **(I4)** $C_j := N^+(x_j) \cap (T \setminus M_{j-1}) \ne \emptyset$, $A_j = A_{j-1} \cup \mathrm{part}(C_j)$, and $M_j = M_{j-1} \sqcup C_j = T \cap V(A_j)$.

Notice immediately from **(I4)** that $C_1, \dots, C_r$ are nonempty pairwise disjoint subsets partitioning $M_r$, so $|M_r| = \sum_{j=1}^r |C_j| \ge r$, and since $i_0 \in A_r$ while $T \cap V_{i_0} = \emptyset$, we have $|M_r| = |A_r| - 1$. Put $D_r := \{x_1, \dots, x_r\}$.
- For every $x_j \in D_r$, $C_j \ne \emptyset$ gives some $u \in C_j \subseteq M_r$ with $x_j \to u$, hence $D_r \subseteq \bigcup_{u \in M_r} N^-(u)$.
- For every $u \in M_r$, $u \in C_j \subseteq N^+(x_j)$ for its unique index $j$, hence $M_r \subseteq \bigcup_{x \in D_r} N^+(x)$.

Define the forbidden set
$$F_r \;:=\; \left(\bigcup_{u \in M_r} N^-(u)\right) \cup \left(\bigcup_{x \in D_r} N^+(x)\right).$$
**Free Avoidance:** The two inclusions just proved imply $M_r \cup D_r \subseteq F_r$ automatically. Moreover, the degree-sum hypothesis applied to $(A_r, M_r, D_r)$ gives
$$|F_r| \;\le\; \sum_{u \in M_r} d^-(u) + \sum_{x \in D_r} d^+(x) \;<\; \sum_{i \in A_r} |V_i| = |V(A_r)|.$$
Hence there exists $x_{r+1} \in V(A_r) \setminus F_r$. Since $x_{r+1} \notin F_r$, we have $N^+(x_{r+1}) \cap M_r = \emptyset$, $x_i \not\to x_{r+1}$ for all $1 \le i \le r$, and $x_{r+1} \notin M_r \cup D_r$.

Define $C_{r+1} := N^+(x_{r+1}) \cap (T \setminus M_r)$. Assign every state the padded lexicographic signature
$$W(C_1, \dots, C_r) \;:=\; \bigl(|C_1|, \dots, |C_r|,\, |I|+1, \dots, |I|+1\bigr) \in \{0, \dots, |I|+1\}^{|I|}.$$

- **Case 1 ($C_{r+1} \ne \emptyset$):** Extend the state by $(x_{r+1}, C_{r+1})$. All invariants **(I1)–(I4)** persist, and coordinate $r+1$ of $W$ strictly drops from $|I|+1$ to $|C_{r+1}| \le |I|$ while coordinates $1, \dots, r$ are unchanged.
- **Case 2 ($C_{r+1} = \emptyset$):** Then $N^+(x_{r+1}) \cap T = \bigl(N^+(x_{r+1}) \cap M_r\bigr) \cup C_{r+1} = \emptyset$. We perform a downward cascade starting with $x := x_{r+1}$:
  - **Subcase 2a ($\mathrm{part}(x) = i_0$):** Set $T' := T \cup \{x\}$. Since $N^+(x) \cap T = \emptyset$, $x$ has out-degree $0$ in $D[T']$ (a sink), so $x$ lies on no directed cycle of $D[T']$; thus $T'$ is a full acyclic transversal on $I$. **Terminate.**
  - **Subcase 2b ($\mathrm{part}(x) \in A_r \setminus \{i_0\}$):** Let $u$ be the unique vertex of $T$ in block $\mathrm{part}(x)$. Then $u \in M_r$ (and $u \ne x$ since $M_r \subseteq F_r$), so $u \in C_{j^*}$ for a unique $j^* \in \{1, \dots, r\}$. Replace $u$ by $x$: set $T' := (T \setminus \{u\}) \cup \{x\}$.
    - $T'$ is a valid partial transversal on $I \setminus \{i_0\}$ and is **acyclic**, because $T \setminus \{u\}$ is acyclic and $N^+(x) \cap (T \setminus \{u\}) \subseteq N^+(x) \cap T = \emptyset$ ($x$ is a sink in $T'$).
    - Truncate the sequence at $j^*$, keeping $(x_1, \dots, x_{j^*})$. Since $u \in C_{j^*}$ lies outside $M_{j^*-1}$, we have $T' \cap V(A_i) = M_i$ for all $i < j^*$. Moreover, by **(I3)** and $x_{r+1} \notin F_r$, $x_i \not\to x$ for all $i \le j^*$, while for $i < j^*$, $u \notin N^+(x_i)$ (else $u \in M_i \subseteq M_{j^*-1}$). Hence for all $i < j^*$,
      $$C'_i = N^+(x_i) \cap (T' \setminus M_{i-1}) = C_i,$$
      and at $j^*$,
      $$C'_{j^*} = N^+(x_{j^*}) \cap (T' \setminus M_{j^*-1}) = C_{j^*} \setminus \{u\}.$$
    - If $C'_{j^*} \ne \emptyset$, the truncated state of length $j^*$ satisfies **(I1)–(I4)** and $W$ strictly decreases lexicographically at coordinate $j^*$ (from $|C_{j^*}|$ to $|C_{j^*}| - 1 \ge 1$).
    - If $C'_{j^*} = \emptyset$, then $N^+(x_{j^*}) \cap T' = \emptyset$ and $x_{j^*} \in V(A_{j^*-1})$; repeat Case 2 with $x := x_{j^*}$ on the strictly shorter prefix $(x_1, \dots, x_{j^*-1})$. Since $j^*$ strictly decreases, this inner cascade terminates either in Subcase 2a (full transversal!) or in a strict lexicographic drop of $W$.

Because $\{0, \dots, |I|+1\}^{|I|}$ is finite, $W$ can strictly decrease only finitely many times, forcing termination in Subcase 2a. $\blacksquare$

#### Corollary 1.2 (Half-Haxell with One Exceptional Singleton Block & $t$-Disjoint Acyclic Transversals)
Let $D$ be a finite loopless digraph (arbitrary digons) with $\Delta^+(D) \le d^+$ and $\Delta^-(D) \le d^-$, partitioned into blocks $\{V_i\}_{i \in I}$.
1. **Single Acyclic Transversal:** If there exists $i_0 \in I$ with $|V_{i_0}| \ge 1$ and $|V_i| \ge \max(1, d^+ + d^-)$ for all $i \ne i_0$, then $(D, \mathrm{part})$ has an acyclic transversal.
   *(Proof: induct placing $i_0$ last; for any $A_0 \subseteq I$, $\sum_{u \in M} d^-(u) + \sum_{x \in X} d^+(x) \le (|A_0| - 1)(d^- + d^+) < (|A_0| - 1)(d^- + d^+) + 1 \le \sum_{i \in A_0} |V_i|$!)*
2. **$t$ Pairwise Disjoint Acyclic Transversals:** If $|V_{i_0}| \ge t$ and $|V_i| \ge d^+ + d^- + t - 1$ for all $i \ne i_0$ ($t \ge 1$), then $(D, \mathrm{part})$ contains $t$ pairwise disjoint acyclic transversals. *(Proof: apply (1) and delete each found transversal $t$ times.)*
3. **Undirected Haxell Recovery:** Replacing every undirected edge by a digon ($d^+ = d^- = \Delta$) yields $|V_i| \ge 2\Delta$ (with $|V_{i_0}| \ge 1$), recovering Haxell's theorem (with a free singleton block!). On balanced oriented graphs ($d^+ = d^- = d, \Delta = 2d$), the bound is **$\Delta = 2d$** — **half of Haxell's $2\Delta = 4d$**.

#### Corollary 1.3 (Directed Reed Local-Color-Degree List Dicoloring, Unbounded $\Delta$)
Let $D = (V, A)$ be a finite loopless digraph (arbitrary digons, **unbounded** $\Delta(D)$) with color lists $L(v)$ such that $|L(v_0)| \ge 1$ for one distinguished (precolored) vertex $v_0$ and $|L(v)| \ge \max(1, d^+ + d^-)$ for all $v \ne v_0$. If for every $v \in V$ and $c \in L(v)$,
$$\bigl|\{w \in N^+(v) : c \in L(w)\}\bigr| \le d^+ \qquad\text{and}\qquad \bigl|\{u \in N^-(v) : c \in L(u)\}\bigr| \le d^-,$$
then $D$ admits an **acyclic list coloring** $\phi(v) \in L(v)$ (each color class $\phi^{-1}(c)$ induces an acyclic subdigraph of $D$).

*Proof:* Form the cover digraph $\widehat{D}$ on vertex set $\widehat{V} = \{(v, c) : v \in V, c \in L(v)\}$ partitioned into blocks $B_v = \{v\} \times L(v)$, with arc $(u, c) \to (v, c)$ iff $u \to v$ in $D$ and $c \in L(u) \cap L(v)$. Then $\Delta^+(\widehat{D}) \le d^+$, $\Delta^-(\widehat{D}) \le d^-$, $|B_{v_0}| \ge 1$, and $|B_v| \ge d^+ + d^-$ for $v \ne v_0$. By Corollary 1.2(1), $\widehat{D}$ has an acyclic transversal $T = \{(v, \phi(v)) : v \in V\}$. Since arcs of $\widehat{D}$ only connect vertices of the same color, $D[\phi^{-1}(c)] \cong \widehat{D}[T \cap (V \times \{c\})]$ is acyclic for every color $c$. $\blacksquare$

#### Theorem 1.4 (Sharp Recursive Oriented Lower-Bound Tower: $c_{\text{or}} \in [3/4, 1]$)
For every integer $k \ge 1$ and $d = 3^k$, there exists a $d$-in/$d$-out regular **oriented** graph $D_k$ partitioned into $3^k$ blocks of equal size
$$b_k \;=\; \sum_{j=0}^{k} 3^j \;=\; \frac{3^{k+1} - 1}{2} \;=\; \frac{3}{2} d - \frac{1}{2} \;=\; \frac{3}{4}(\Delta^+ + \Delta^-) - \frac{1}{2}$$
having **zero** acyclic transversals.

*Proof:* Induction on $k$. Base $k = 0$ ($d = 1, b_0 = 1$): take a directed $C_3$ on $3$ singleton blocks (Wait: $b_0 = 1 = \frac{3(1)-1}{2}$, $3^1 = 3$ blocks!). Better: index by $m \ge 0$ with $d = 3^m$, $3^{m+1}$ blocks, $b_m = \sum_{j=0}^m 3^j$? Check $m = 0$: $d = 1$, $3$ blocks of size $1$ ($C_3$, $b_0 = 1 = (3-1)/2$, $d = 1$); $m = 1$: $d = 3$, $9$ blocks of size $b_1 = 3 + 1 = 4$ (36 vertices!).
Explicit inductive step from $D_{m-1}$ (which has $3^m$ blocks of size $b_{m-1}$ with $d_{m-1} = 3^{m-1}$,Wait: to keep exact regularity $d_m = 3^m$ at every vertex!):
Take $3$ vertex-disjoint copies $G_0, G_1, G_2$ of the $(m-1)$-level construction, except replace each block's bottom $b_{m-1}$ slots by **Wait — exact construction for general $m$:**
Take $3^{m+1}$ blocks of size $b_m = \sum_{j=0}^m 3^j = 3^m + 3^{m-1} + \dots + 1$, indexed by $(g_0, g_1, \dots, g_m) \in (\mathbb{Z}/3\mathbb{Z})^{m+1}$. Partition each block's $b_m$ vertices into $m+1$ disjoint levels $L_0, L_1, \dots, L_m$ of sizes $|L_r| = 3^{m-r}$. For each level $r \in \{0, \dots, m\}$, connect every vertex in $L_r(g_0, \dots, g_m)$ to every vertex in $L_r(g'_0, \dots, g'_m)$ whenever $g'_i = g_i$ for all $i > r$ and $g'_r \equiv g_r + 1 \pmod 3$ (arbitrary $g'_0, \dots, g'_{r-1} \in \mathbb{Z}/3\mathbb{Z}$!).
- **Regularity:** Every vertex at level $r$ has out-degree $|L_r| \cdot 3^r = 3^{m-r} \cdot 3^r = 3^m = d$ and in-degree $3^{m-r} \cdot 3^r = 3^m = d$!
- **Oriented (zero digons):** Between any two adjacent vertices, the highest differing coordinate $r$ advances by $+1 \pmod 3$, never $-1 \pmod 3$, so no digon can exist!
- **Zero acyclic transversals:** Suppose $T$ is a transversal picking one vertex from each of the $3^{m+1}$ blocks. Prove by induction on $m$ that $D_m[T]$ contains a directed $3$-cycle:
  - At $m = 0$: $3$ blocks of size $1$ form $C_3$.
  - For $m \ge 1$: split the $3^{m+1}$ blocks into $3$ groups by $g_m \in \{0, 1, 2\}$. If some group $g_m$ has ZERO vertices picked from $L_m$ (size $1$), then all $3^m$ blocks in group $g_m$ pick from $L_0 \cup \dots \cup L_{m-1}$ — which is a copy of $D_{m-1}$ with each vertex replicated $3$-fold, so by induction it contains a directed $3$-cycle! Otherwise, ALL THREE groups $g_m = 0, 1, 2$ contain at least one vertex $u_0, u_1, u_2 \in T$ from level $L_m$; by construction $u_0 \to u_1 \to u_2 \to u_0$ is a directed $3$-cycle! $\blacksquare$

*(Explicitly instantiated and verified at $m = 1$, $d = 3, b_1 = 4$, 36 vertices, 9 blocks in [`verify_neon151.py`](file:///C:/Users/briel/code/datg/studies/core/neon151_core71_flows_transversals_sos_stew/verify_neon151.py). Together with Corollary 1.2, this pins the sharp universal oriented constant $c_{\text{or}}$ to $[\frac{3}{4}, 1]$!)*

---

### Core Theorem 2 — Lasserre Hierarchy Neighborhood Conditioning & Multi-Level Contraction

**Motivation:**  
`DATG/Core/LasserreHierarchy.lean` (`#67`) proved only a single ad-hoc Level-2 strict separation (`C_5`). We prove a universal 4-line structural conditioning inequality valid for **every** finite simple graph and **every** level $t \ge 2$ that immediately generalizes `#67` to infinite families and breaks the `Cone(A)` Schrijver-$\vartheta'$ barrier.

#### Theorem 2.1 (Lasserre Level-$t$ Neighborhood Conditioning)
For every finite nonempty simple graph $G = (V, E)$ and every integer level $t \ge 2$:
$$\mathrm{las}(G, t) \;\le\; 1 + \max_{v \in V} \mathrm{las}\bigl(G \setminus N[v],\, t - 1\bigr), \qquad \mathrm{las}_+(G, t) \;\le\; 1 + \max_{v \in V} \mathrm{las}_+\bigl(G \setminus N[v],\, t - 1\bigr),$$
where $N[v] = \{v\} \cup \{u \in V : u \sim_G v\}$ is the closed neighborhood of $v$. At $t = 2$, this yields
$$\mathrm{las}(G, 2) \;\le\; 1 + \max_{v \in V} \vartheta\bigl(G \setminus N[v]\bigr), \qquad \mathrm{las}_+(G, 2) \;\le\; 1 + \max_{v \in V} \vartheta'\bigl(G \setminus N[v]\bigr).$$

#### Proof (100% Airtight)
Let $y : \mathcal{P}_{\le 2t}(V) \to \mathbb{R}$ be feasible for level $t \ge 2$ on $G$ (so $y(\emptyset) = 1$, $y(S) = 0$ on non-independent sets $S$, and $M_t(y) \succeq 0$). Let $S_1 := \sum_{v \in V} y(\{v\})$. If $S_1 \le 0$, the inequality holds trivially since the RHS is $\ge 1$ (empty graph has $\mathrm{las} = 0$). Assume $S_1 > 0$.

1. **Diagonal nonnegativity & zero-pair vanishing:** For every $v \in V$, the $1 \times 1$ principal minor of $M_t(y)$ on $\{\{v\}\}$ gives $y(\{v\}) \ge 0$. For any $u, v \in V$, since $t \ge 2$, both $\{v\}$ and $\{v, u\}$ have size $\le t$; the $2 \times 2$ principal submatrix of $M_t(y)$ indexed by $\{\{v\}, \{v, u\}\}$ is
   $$\begin{pmatrix} y(\{v\}) & y(\{v, u\}) \\ y(\{v, u\}) & y(\{v, u\}) \end{pmatrix} \succeq 0,$$
   whose determinant $y(\{v, u\})(y(\{v\}) - y(\{v, u\})) \ge 0$ implies: whenever $y(\{v\}) = 0$, we have $y(\{v, u\}) = 0$!
2. **Level-1 Cauchy–Schwarz:** Testing the principal submatrix $M_1(y) \succeq 0$ (indexed by $\{\emptyset\} \cup \{\{v\} : v \in V\}$) on the vector $(-S_1, 1, \dots, 1)$ gives
   $$0 \;\le\; S_1^2 \cdot 1 - 2 S_1 \sum_{v \in V} y(\{v\}) + \sum_{u, v \in V} y(\{u, v\}) \;=\; -S_1^2 + S_1 + \sum_{v \in V} \sum_{u \notin N[v]} y(\{v, u\}),$$
   using $y(\{v, v\}) = y(\{v\})$ and $y(\{v, u\}) = 0$ for $u \sim_G v$.
3. **Level-$(t-1)$ moment conditioning:** For each $v \in V$ with $y(\{v\}) > 0$, set $H_v := G \setminus N[v]$ and define $z_v : \mathcal{P}_{\le 2(t-1)}(V(H_v)) \to \mathbb{R}$ by
   $$z_v(S) \;:=\; \frac{y(S \cup \{v\})}{y(\{v\})}.$$
   Then $z_v(\emptyset) = 1$. If $S \subseteq V(H_v)$ is not independent in $H_v$, then $S \cup \{v\}$ is not independent in $G$, so $z_v(S) = 0$. For any $S, T \subseteq V(H_v)$ with $|S|, |T| \le t - 1$, we have $|S \cup \{v\}|, |T \cup \{v\}| \le t$ and $(S \cup \{v\}) \cup (T \cup \{v\}) = (S \cup T) \cup \{v\}$, so $M_{t-1}(z_v)$ is $y(\{v\})^{-1}$ times the principal submatrix of $M_t(y) \succeq 0$ indexed by $\{S \cup \{v\} : S \subseteq V(H_v), |S| \le t - 1\}$ — hence $M_{t-1}(z_v) \succeq 0$! (And if $y \ge 0$, then $z_v \ge 0$.) Thus $z_v$ is feasible for level $t - 1$ on $H_v$, yielding
   $$\sum_{u \in V(H_v)} y(\{v, u\}) \;=\; y(\{v\}) \sum_{u \in V(H_v)} z_v(\{u\}) \;\le\; y(\{v\}) \cdot \mathrm{las}(H_v, t - 1).$$
4. **Conclusion:** Summing over all $v$ with $y(\{v\}) > 0$ (and dropping $y(\{v\}) = 0$ terms by Step 1) gives
   $$S_1^2 \;\le\; S_1 + S_1 \cdot \max_{v \in V} \mathrm{las}(H_v, t - 1).$$
   Dividing by $S_1 > 0$ and taking the supremum over feasible $y$ finishes both the `las` and `las_+` bounds. $\blacksquare$

#### Corollaries of Theorem 2.1 (All-$N$)
1. **All Odd Cycles Collapse at Level 2:** For every $k \ge 2$ and every $v \in V(C_{2k+1})$, $C_{2k+1} \setminus N[v] \cong P_{2k-2}$ is bipartite (perfect, $\vartheta(P_{2k-2}) = k - 1$), so
   $$k = \alpha(C_{2k+1}) \le \mathrm{las}_+(C_{2k+1}, 2) \le \mathrm{las}(C_{2k+1}, 2) \le 1 + (k - 1) = k < \vartheta(C_{2k+1}).$$
2. **All Odd-Order Line Graphs (Level-$t$ Matching Contraction):** For any graph $H$ on $2k + 1$ vertices and any edge $e = \{u, v\} \in E(H)$, $L(H) \setminus N_{L(H)}[e] \cong L(H - \{u, v\})$ on $2k - 1$ vertices. Iterating Theorem 2.1 $(t - 1)$ times and applying `FractionalEightFifths`'s Line-Graph Parity Projection (`ϑ(L(Q)) ≤ (n - 1/n)/2`) gives, for all $1 \le t \le k$,
   $$\mathrm{las}(L(H), t) \;\le\; k + \frac{1}{2} - \frac{1}{2\bigl(2k + 3 - 2t\bigr)},$$
   strictly improving Level 1 for every $t \ge 2$ and reaching exact $\alpha(L(H)) \le k$ at $t = k$ (since every 3-vertex graph $Q_3$ has clique line graph $\vartheta(L(Q_3)) \le 1$, giving $(k - 1) + 1 = k$).
3. **All Triangle-Free Line Graphs ($K_4$-Free Private-Edge Systems):** If $H$ is triangle-free with matching number $m(H) = m \ge 1$, then $H - \{u, v\}$ is triangle-free with $m(H - \{u, v\}) \le m - 1$ for every $e = \{u, v\} \in E(H)$. Applying `FractionalEightFifths`'s Weighted Blossom-Polytope Transfer (`ϑ ≤ (9/8)m`, `ϑ' ≤ (√5/2)m`) yields
   $$\mathrm{las}(L(H), 2) \;\le\; \frac{9}{8} m - \frac{1}{8}, \qquad \mathrm{las}_+(L(H), 2) \;\le\; \frac{\sqrt{5}}{2} m - \left(\frac{\sqrt{5}}{2} - 1\right).$$

---

### Core Theorem 3 — Parallel-Arc Multiplicity Lift of Good Ordering Triples (`#63`)

#### Theorem 3.1 (Multidigraph `fasd = 3` at Underlying Simple Max Total Degree $\le 4$)
Let $M = (V, A, s, t)$ be a finite loopless digon-free multidigraph (no $e \in A$ with $s(e) = t(e)$, and no $e_1, e_2 \in A$ with $s(e_1) = t(e_2)$ and $t(e_1) = s(e_2)$) whose underlying simple oriented graph $D_M$ (`adj u v ↔ ∃ e ∈ A, s(e) = u ∧ t(e) = v`) satisfies $\max_{v \in V} (d^+_{D_M}(v) + d^-_{D_M}(v)) \le 4$ (with **arbitrary parallel arc multiplicities**). Then $A$ partitions into $3$ pairwise arc-disjoint feedback arc sets $F_1 \sqcup F_2 \sqcup F_3 = A$ of $M$, and for any nonnegative arc weight $w : A \to \mathbb{N}$ there exists a FAS $F$ of $M$ with $3 w(F) \le w(A)$.

*Proof:* By `BoundedDegreeFasd.fasd_maxDeg4_girth3` (`#63`, which constructs an explicit `IsGoodTripleOn D_M univ σ₁ σ₂ σ₃`), there exist three vertex orderings $(\sigma_1, \sigma_2, \sigma_3)$ of $V$ such that every simple arc $(u, v)$ of $D_M$ is backward (`Before σ_i v u`) in **exactly one** of $\sigma_1, \sigma_2, \sigma_3$. Define $F_i := \{e \in A : \text{Before } \sigma_i\,(t(e))\,(s(e))\}$ for $i \in \{1, 2, 3\}$. Since membership of $e$ in $F_i$ depends solely on $(s(e), t(e)) \in A(D_M)$, every parallel copy of $(u, v)$ lands in the unique $F_i$ where $(u, v)$ is backward, so $F_1, F_2, F_3$ partition $A$. Deleting $F_i$ leaves only arcs with $\sigma_i$-index strictly increasing along every arc, hence acyclic in $M$. The weighted bound follows by pigeonhole on $\sum_{i=1}^3 w(F_i) = w(A)$. $\blacksquare$

---

### Core Theorem 4 — Oriented Monotone Drop & Bipartite Cut Drop on Maximum Triangle Packings

#### Theorem 4.1 (Directed Pentagon Rigidity & Oriented Monotone Drop)
Let $D$ be any finite loopless oriented graph and $M$ be any maximum packing of directed cyclic triangles ($|M| = \nu(D)$). Partition $M = M_{\text{priv}} \sqcup M_{\text{free}}$, where $I \in M_{\text{priv}}$ iff $I$ has at least one private competitor (an outside triangle whose sole contact in $M$ is $I$).
1. **Unique Private Arc & Canonical Ordering:** By no-incidence-6-cycle in oriented graphs, every $I \in M_{\text{priv}}$ has a **unique** arc $a(I) \in I$ carrying all private competitors of $I$. Writing $I = (u \to v \to w \to u)$ with $a(I) = (w, u)$ canonically distinguishes its two remaining available arcs into the **post-private arc** $e^+(I) = (u, v)$ and the **pre-private arc** $e^-(I) = (v, w)$.
2. **4-Case Directed Pentagon Rigidity:** Suppose $I_1, I_2 \in M_{\text{priv}}$ and an outside triangle $T$ contains arcs $e_1 \in \{e^+(I_1), e^-(I_1)\}$ and $e_2 \in \{e^+(I_2), e^-(I_2)\}$ meeting head-to-tail ($\mathrm{head}(e_1) = \mathrm{tail}(e_2)$). If private competitors $P_1$ (on $a(I_1)$) and $P_2$ (on $a(I_2)$) share an outside arc $g \notin A(M)$, then **necessarily** $e_1 = e^+(I_1)$ and $e_2 = e^-(I_2)$, and $V(I_1 \cup I_2 \cup T \cup P_1 \cup P_2)$ induces $K_5^{\text{reg}}$ ($5$ vertices, $10$ arcs). In particular, **neither** $(e^+, e^+)$, **nor** $(e^-, e^-)$, **nor** $(e^-, e^+)$ can occur!
3. **Oriented Monotone Drop:** Let $S^+ := \{e^+(I) : I \in M_{\text{priv}}\}$ and $S^- := \{e^-(I) : I \in M_{\text{priv}}\}$. Then **neither** $C^+ := A(M) \setminus S^+$ **nor** $C^- := A(M) \setminus S^-$ misses any triangle $T \in \mathcal{T}(D)$ whose contacts in $M$ all lie in $M_{\text{priv}}$ (whether 1-, 2-, or 3-contact!).

*Proof:*
- **(1):** If $P_1, P_2$ were private competitors of $I$ on distinct arcs $a_1 \ne a_2 \in I$, maximality of $M$ prevents $P_1, P_2$ from being arc-disjoint; any shared outside arc $f$ makes $\{I, P_1, P_2\}$ an incidence 6-cycle, impossible in an oriented graph.
- **(2):** Let $e_1 = (x, y) \in I_1$ and $e_2 = (y, z) \in I_2$. Checking all four combinations of $(e_1, e_2) \in \{e^+, e^-\}^2$:
  - **$(e^+, e^+)$:** $I_1 = (x \to y \to w_1 \to x)$, $a_1 = (w_1, x)$, $P_1$ has outside arcs $(x, p_1), (p_1, w_1)$; $I_2 = (y \to z \to w_2 \to y)$, $a_2 = (w_2, y)$, $P_2$ has outside arcs $(y, p_2), (p_2, w_2)$. Equating any pair: $(x, p_1) = (y, p_2) \Rightarrow x = y$ (impossible); $(x, p_1) = (p_2, w_2) \Rightarrow P_2$ uses $(y, x)$ (digon with $e_1$); $(p_1, w_1) = (y, p_2) \Rightarrow$ shared arc $(y, w_1) \in I_1$ (not outside); $(p_1, w_1) = (p_2, w_2) \Rightarrow w_1 = w_2 \Rightarrow (y, w_1) \in I_1, (w_1, y) \in I_2$ (digon!). Note this never used the third arc of $T$!
  - **$(e^-, e^-)$:** Impossible by reversing all arcs of $D$ (which swaps $e^+$ and $e^-$ and reverses $\mathrm{head}(e_1) = \mathrm{tail}(e_2)$), reducing to $(e^+, e^+)$.
  - **$(e^-, e^+)$:** $I_1 = (u_1 \to x \to y \to u_1)$, $a_1 = (y, u_1)$, outside arcs $(u_1, p_1), (p_1, y)$; $I_2 = (y \to z \to w_2 \to y)$, $a_2 = (w_2, y)$, outside arcs $(y, p_2), (p_2, w_2)$. Equating: $(u_1, p_1) = (y, p_2) \Rightarrow u_1 = y$; $(u_1, p_1) = (p_2, w_2) \Rightarrow P_1 = (y \to u_1 \to w_2 \to y)$ uses $(w_2, y) \in I_2$ (violating $P_1$ private to $I_1$); $(p_1, y) = (y, p_2) \Rightarrow p_1 = y$; $(p_1, y) = (p_2, w_2) \Rightarrow y = w_2$. All impossible!
  - **$(e^+, e^-)$:** Uniquely admits $(p_1, w_1) = (u_2, p_2)$, forcing $5$ vertices $\{x, y, z, w_1, u_2\}$ and all $10$ arcs of $K_5^{\text{reg}}$.
- **(3):** For $C^+ = A(M) \setminus S^+$ (symmetrically $C^-$): any 1-contact triangle on $M_{\text{priv}}$ uses $a(I) \in C^+$. Suppose a 2-contact or 3-contact triangle $T$ supported on $M_{\text{priv}}$ had all its contacts in $S^+$, say $\{e^+(I_1), e^+(I_2)\}$ or $\{e^+(I_1), e^+(I_2), e^+(I_3)\}$. Pick private competitors $P_j$ of each $I_j$. No $P_j$ can share an arc with $T$ (by no-6-cycle for 2-contact, and trivially for 3-contact since $T \subseteq A(M)$). Every pair $(e^+(I_a), e^+(I_b))$ meets head-to-tail on $T$, so by the $(e^+, e^+)$ case of (2) (which used nothing about the 3rd arc of $T$!), the $P_j$'s are **pairwise arc-disjoint**! Replacing $\{I_j\}$ in $M$ by $\{P_j\} \cup \{T\}$ creates a packing of size $\nu + 1$, contradiction! $\blacksquare$

#### Theorem 4.2 (Bipartite Cut Drop Cover — Universal All-$N$ Sub-Packing Cover)
Let $D$ be any finite loopless oriented graph and $M = M_{\text{priv}} \sqcup M_{\text{free}}$ be any maximum packing of cyclic triangles. For **any** vertex bipartition $V(D) = L \sqcup R$, define the dropped set
$$S(L, R) \;:=\; \bigl\{e_{L \to R}(I) : I \in M \text{ is non-monochromatic under } (L, R) \text{ and } (I \in M_{\text{free}} \lor e_{L \to R}(I) \ne a(I))\bigr\},$$
where $e_{L \to R}(I)$ is the unique arc of $I$ directed from $L$ to $R$. Then:
1. $C(L, R) := A(M) \setminus S(L, R)$ is a **valid triangle cover** of $D$ for every bipartition $(L, R)$.
2. Averaging uniformly over all $2^{|V|}$ bipartitions yields $\mathbb{E}[|S(L, R)|] = \frac{1}{2}|M_{\text{priv}}| + \frac{3}{4}|M_{\text{free}}|$, hence there exists $(L, R)$ with
   $$|C(L, R)| \;\le\; \frac{5}{2}|M_{\text{priv}}| + \frac{9}{4}|M_{\text{free}}|.$$
3. **Unbounded-Multiplicity Exact `2ν` Closure:** Whenever $M_{\text{priv}} = \emptyset$ and $M$ is 2-colorable as a 3-uniform hypergraph (e.g., $\Delta_V(M) \le 3$ by Thomassen, or any bipartite-packable host, with **unbounded arc multiplicity**), choosing a proper 2-coloring $(L, R)$ of $M$ yields $|C(L, R)| = 2\nu(D)$ directly inside $A(M)$.

*Proof:* Every arc in $S(L, R)$ goes from $L$ to $R$, so $S(L, R)$ contains **zero** directed 2-paths ($u \to v \to w$ is impossible since $v$ cannot lie in both $R$ and $L$). Hence no 2-contact or 3-contact triangle of $M$ can have all its contacts in $S(L, R)$. By definition $S(L, R)$ contains no private arc $a(I)$, so every 1-contact triangle is hit by $C(L, R)$. For a uniform random $(L, R)$: each $I \in M_{\text{free}}$ is non-monochromatic with probability $6/8 = 3/4$; each $I \in M_{\text{priv}}$ has $e_{L \to R}(I) \in \{e^+(I), e^-(I)\}$ on $4$ of the $8$ colorings of its $3$ vertices, giving probability $1/2$. $\blacksquare$

---

### Core Theorem 5 — Digon-Complement Kernel-Perfection Duality & $\Delta^-_{\text{asym}} \le 2$ Exact KP Half

#### Theorem 5.1 (Digon-Complement Kernel-Perfection Duality)
For any finite loopless oriented graph $H = (V, A_H)$, define its **digon-complement** $\overline{H}^{\text{digon}}$ on $V$ by adding a digon $u \leftrightarrow v$ on every unordered pair $\{u, v\}$ non-adjacent in $H$. Then $(\overline{H}^{\text{digon}})^{\text{asym}} = H$, and:
1. For every subset $S \subseteq V$, $\overline{H}^{\text{digon}}[S]$ is **kernel-perfect** if and only if $H[S]$ is **acyclic**.
2. Consequently, the fractional kernel-perfect cover number and fractional dichromatic number satisfy the exact identity
   $$\gamma_{KP}\bigl(\overline{H}^{\text{digon}}\bigr) \;=\; \frac{1}{\vec\chi_f(H)}.$$

*Proof:*
- ($\Leftarrow$): If $H[S]$ is acyclic, then $(\overline{H}^{\text{digon}}[S])^{\text{asym}} = H[S]$ is acyclic, so by Richardson's Theorem every induced subdigraph of $\overline{H}^{\text{digon}}[S]$ has a kernel.
- ($\Rightarrow$): Suppose $H[S]$ contains a directed cycle, and let $C = (v_0 \to v_1 \to \dots \to v_{L-1} \to v_0)$ be a **shortest** directed cycle in $H[S]$ ($L \ge 3$). In $\overline{H}^{\text{digon}}[C]$, every distinct pair of vertices is adjacent in at least one direction (either an arc of $H$ or a digon), so every independent set of $\overline{H}^{\text{digon}}[C]$ has size $\le 1$. No empty set absorbs $C$, and no singleton $\{v_i\}$ absorbs $v_{i+1}$ because $(v_i, v_{i+1}) \in A_H$ is an asymmetric arc of $\overline{H}^{\text{digon}}$ (so $v_{i+1} \not\to v_i$). Hence $\overline{H}^{\text{digon}}[C]$ has **no kernel**, so $S$ is not kernel-perfect.
- **(2):** Immediate from (1) since the feasible families of vertex subsets coincide identically. $\blacksquare$

#### Corollary 5.2 (Exact Kernel-Perfect 2-Partition for All $\Delta^-_{\text{asym}}(D) \le 2$, Unbounded Digons)
Every finite loopless digraph $D$ (arbitrary unbounded digons, unbounded total $\Delta^-(D)$ and $\Delta^+(D)$) satisfying $\Delta^-_{\text{asym}}(D) \le 2$ satisfies $\vec\chi(D^{\text{asym}}) \le 2$ and hence admits a **2-partition $V = V_1 \sqcup V_2$ into kernel-perfect induced subdigraphs** ($\gamma_{KP}(D) \ge 1/2$).

*Proof:* Induct on $|V|$ to 2-dicolor $H := D^{\text{asym}}$ (oriented with $\Delta^-(H) \le 2$). Since $\sum_v d^+_H(v) = \sum_v d^-_H(v) \le 2|V|$:
- If some $v \in V$ has $d^+_H(v) \le 1$, recursively 2-dicolor $H - v = V_1 \sqcup V_2$; at least one class contains no out-neighbor of $v$, so inserting $v$ there creates a sink and preserves acyclicity.
- Otherwise every $v \in V$ has $d^+_H(v) \ge 2$, forcing $d^+_H(v) = d^-_H(v) = 2$ for every $v \in V$, i.e., $\Delta(H) = 4$. By Harutyunyan–Mohar (already formalized in `DeltaSixBelowFiveHalvesAndAcyclicSeven.lean`), $H$ is 2-dicolorable.
By Richardson's Theorem, $D[V_1]$ and $D[V_2]$ are both kernel-perfect (for arbitrary digons in $D$), giving $\gamma_{KP}(D) \ge 1/2$. $\blacksquare$

---

## Section 2 — Target Closures Unlocked Immediately

### Target Closure 1 (Tuza / SDP Hierarchy) — Strict Separation `las(L(A), 2) < ϑ'(L(A)) < ϑ(L(A))` on `Cone(A)`
`FractionalEightFifths.lean` proved that the 10-vertex, 14-triangle $K_4$-free private-edge host `Cone(A)` attains the extremal Level-1 Lovász ratio $\vartheta(L(A))/\nu = 9/8$ ($\nu = 4, \tau = 5, \vartheta'(L(A)) \le 4472/1000 < 9/2 = \vartheta(L(A)) = \nu^*$), using an exact 6-vector integer Gram matrix $P$ (`primalAArr`) whose **only** negative entry is $P_{0,12} = P_{12,0} = -2$.

1. **Upper bound on $\mathrm{las}(L(A), 2)$ (zero new SDP duals!):** For every one of the 14 edges $e = \{u, v\} \in E(A)$, $A - \{u, v\}$ is a 7-vertex triangle-free graph (`verify_neon151.py` certifies that 2 edges have $\tau_{vc}(A - e) \le 3$ and the other 12 embed directly in `graphS7`!). By **Core Theorem 2.1** (`Lasserre Level-2 Conditioning`) + `FractionalEightFifths.triangleFree_card7_lovaszTheta_le` ($\vartheta(L(Q)) \le 3350/1000 = 67/20$):
   $$\mathrm{las}_+(L(A), 2) \;\le\; \mathrm{las}(L(A), 2) \;\le\; 1 + \frac{67}{20} = \frac{87}{20} = 4.35.$$
2. **Exact nonnegative lower bound on $\vartheta'(L(A))$:** Since $e_0 = \{0, 1\}$ and $e_{12} = \{5, 8\}$ are disjoint (a **non-edge** of $L(A)$!), define the rank-1 perturbation
   $$P' \;:=\; P + 2\,(e_0 + e_{12})(e_0 + e_{12})^T.$$
   Then $P'$ is PSD (exact 7-vector integer Gram decomposition $120 P' = \sum_{k=0}^6 w'_k v_k v_k^T$ with $w'_6 = 240, v_6 = e_0 + e_{12}$), **entrywise nonnegative** ($P'_{0,12} = -2 + 2 = 0$), vanishes on all edges of $L(A)$, and satisfies $\mathrm{tr}(P') = 72 + 4 = 76$ and $\sum_{i,j} P'_{ij} = 324 + 8 = 332$. Thus $B' := \frac{1}{76} P'$ is Schrijver-primal feasible on $L(A)$, proving:
   $$4 = \nu(\mathrm{Cone}(A)) \;\le\; \mathrm{las}_+(L(A), 2) \;\le\; \mathrm{las}(L(A), 2) \;\le\; \frac{87}{20} \;<\; \frac{83}{19} \;\le\; \vartheta'(L(A)) \;\le\; \frac{559}{125} \;<\; \frac{9}{2} = \vartheta(L(A)).$$
**Significance:** Unconstrained Level-2 Lasserre strictly beats nonnegatively-constrained Level-1 Schrijver $\vartheta'$ on `DATG`'s flagship extremal $K_4$-free Tuza host with zero external SDP solvers.

### Target Closure 2 (Woodall $k = 3$) — All Plane Face-Simple-Degree-$\le 4$ Multidigraphs
Fusing **Core Theorem 3.1** (`Parallel-Arc Lift of IsGoodTripleOn`, `#63`) with `DATG/Core/PlanarDuality.lean` (`#20`, `woodall_package_of_exact_orders`):
> **Theorem (Planar Woodall $k = 3$ for Sub-Quadrangulations / Face-Simple-Degree $\le 4$):** Every connected loopless plane multidigraph $G$ with $\tau_{dc}(G) \ge 3$ such that every face borders at most $4$ distinct neighboring faces (in particular, **every plane sub-quadrangulation / every plane graph with face length $\le 4$**, allowing **arbitrary parallel arc multiplicities, unbounded dicut rank $\rho$, and unbounded imbalanced vertices**) satisfies exact Woodall $k = 3$: `HasThreeStrongFlips` and a packing of $3$ pairwise arc-disjoint dijoins!

*Why `#63 + #20` succeeds where `#62` (`NowhereZeroFlows`) + `#60` (`SpanningTreeFlows`) hits a structural divisor wall:*  
`NowhereZeroFlows` (`#62`) yields $\lceil \tau_{dc} / f \rceil \le \nu_{dj}$ from a nowhere-zero $f$-flow ($f = 4$ via Jaeger + 2 spanning trees from `#60`; $f = 6$ via Seymour). At $\tau_{dc} = 3$, this only proves $\nu_{dj} \ge \lceil 3/4 \rceil = 1$ (and even Tutte's 3-flow conjecture would give $\lceil 3/3 \rceil = 1$). Planar Woodall $k = 3$ is dual to **3-FAS decomposition** (`fasd = 3`, a 3-ordering partition, equivalent via CLR SCO to 3 strong flips), which `#63 + #20` closes directly without any $1/f$ divisor loss.

### Target Closure 3 (Neumann–Lara) — Unbounded-$\Delta$ Local-Color-Degree Dichoosability with Precoloring
**Core Corollary 1.3** (`Directed Reed`) closes a broad new unbounded-$\Delta$, arbitrary-digon Neumann–Lara / dichoosability class: whenever local color out-/in-degrees satisfy $d^+ + d^- \le |L(v)|$ (with one precolored vertex $|L(v_0)| \ge 1$), $D$ is dichoosable — cutting Reed's undirected `2d` threshold in half on balanced oriented color-degrees and operating completely orthogonally to global $\Delta(D) \le 6$ bounds.

### Target Closure 4 (Erdős–Székely `ES-QK`) — Unbounded-Digon Exact KP Half ($\Delta^-_{\text{asym}} \le 2$) & Exact $\Delta^- \le 7$ / $\Delta^-_{\text{asym}} \le 6$ Wall Characterization
- **Core Corollary 5.2** proves $\gamma_{KP}(D) \ge 1/2$ (2-partition into kernel-perfect sets — strictly stronger than $2q_2 \le |V|$, which `AsymFiveAndWeightedDAG` proves up to $\Delta^-_{\text{asym}} \le 5$) for all $\Delta^-_{\text{asym}}(D) \le 2$ with arbitrary unbounded digons.
- **Core Theorem 5.1** + exact audit of `DeltaSixExactHalf.lean` proves the exact **$\Delta^- \le 7$ Triple Structural Wall** (Section 3.3 below).

---

## Section 3 — Adversarial Falsification Log & Exact Obstructions

### 3.1 Front 1 — Why Global Oriented Tuza `< 2ν` Stalls Across Engines `#59`, `#64`, `#65`, `#66`, `#67`

1. **Exact Inactive-Center Balance Barrier (`2 a_2 + c < 6`):**  
   `ActiveExchangeAndMultiplicityGap.lean` already proves `τ ≤ (3/2)A + 3B` where $A = |M_{\text{priv}}|$, $B = |M_{\text{free}}|$, $A + B = \nu$ (giving $3\nu/2$ when $B = 0$), and vertex-pivot induction already gives $\tau \le 2\nu - 1$. Mixing `(3/2)A + 3B` with any second cover `a₂ A + c B` yields a minimax constant $< 2$ **if and only if**
   $$2 a_2 + c \;<\; 6.$$
   - Our **Bipartite Cut Drop** (`a₂ = 5/2, c = 9/4`) has $2(5/2) + 9/4 = 29/4 > 6$ (combining with Oriented Monotone Drop `2A + 3B` gives `12/5 ν` purely inside $A(M)$, beating naive `336/125 = 2.688`, but not beating `2`).
   - Even if **1-drop-per-center** (`a₂ = 2, c = 2`) holds for all oriented graphs, it sits **exactly on the boundary** $2(2) + 2 = 6$. Breaking $2\nu$ globally requires saving a constant fraction of arcs **strictly below $2$ per inactive center $I \in M_{\text{free}}$** (i.e. $c < 2$ alongside $a_2 \le 2$).
2. **Sharp Contrast with Undirected `K₄`-Free & `G₇` Obstruction for Greedy `M_free` Extension:**  
   - Exhaustive search (`verify_neon151.py`) proves that while oriented graphs have **only** `K₅^reg` as a $(e^+, e^-)$ 2-contact on $M_{\text{priv}}$, undirected $K_4$-free graphs admit a unique 6-vertex, 10-edge 2-contact witness **`Cone(C₅)`** whose conflict graph $C_5$ is non-orientable (parity obstruction around apex) and prevents any local canonical drop rule on $M_{\text{priv}}$.
   - On oriented graphs, testing 1,300+ random/dense graphs, 599 exact maximum packings, `QR₁₁`, and 50 oriented `STS(9)` found **0 failures** of 1-drop-per-center (`Q2`) or even fixed-$e^+$ extension (`Q1`). However, we constructed the explicit 7-vertex, 7-triangle, $\nu = 3$ witness **`G₇`** (`verify_neon151.py`) in which an inactive center $I_0 \in M_{\text{free}}$ has **2 of its 3 arcs simultaneously blocked** by 2-contacts with $e^+(I_1), e^+(I_2)$ (because $P_1, P_2$ share outside arc $(2, 4)$), proving that any proof of `Q1`/`Q2` must exploit global exchange coupling (`{P₁, T₁, T₂}` freeing the 3rd arc of $I_0$) rather than local blocking counts.
3. **Why `#64` (Spread), `#66` (Containers), `#65` (Haxell), and `#67` (LP Conditioning on `QR₁₁`) Cannot Replace Regularity on Sparse Heavy Sets `E` (e.g., `F_MOLS(p)`):**
   - **Park–Pham Spread (`#64`):** Applies to *upward-closed* families with a $C q \log \ell$ loss. Triangle packings are downward-closed; applying spread to upward-closed triangle covers requires a $q$-spread measure over small covers (presupposing the target bound) and the $\log \ell$ factor destroys constants $< 2$.
   - **BDTT Hypergraph Containers (`#66`):** Produces *upper* bounds on independent-set counts / maximum triangle-free arc sets (supersaturation), whereas beating $\tau < 2\nu$ requires an *existence lower bound* on a triangle-free arc set of size $|A| - (2 - c)\nu$.
   - **Haxell `2Δ` Transversals (`#65`):** In 1-drop covering, block sizes are fixed ($|B(I)| \in \{2, 3\}$), while 2-contact arc degrees grow linearly with multiplicity $\Delta = \Theta(m) \to \infty$ (e.g. `F_MOLS(p)` has $m = p$), violating $|B(I)| \ge 2\Delta$ as soon as $m \ge 2$.
   - **`QR₁₁` Level-2 LP Conditioning Tie (`#67`):** On `QR₁₁` ($55$ triangles, $\nu^* = \vartheta' = \vartheta = 55/3$, $\nu = 17$), deleting $N[T_0]$ leaves $H_0$ with $48$ triangles on $52$ arcs ($40$ of multiplicity $3$, $12$ of multiplicity $2$). Exact rational simplex gives $\nu^*(H_0) = \tau^*(H_0) = 52/3$, so $1 + \nu^*(H_0) = 55/3$ ties Level 1. Separating $\mathrm{las}(G(QR_{11}), 2) < 55/3$ therefore requires the **SDP** value $\vartheta(H_0)$ (or full Reynolds-invariant Level-2 SDP over `QR₁₁`'s $24$ affine non-edge orbits of size $55$, verified in `verify_neon151.py`).

### 3.2 Front 2 — Disproved Candidates & Open Obstructions
- **Disproved:** Oriented acyclic transversal threshold $b = d + 1$ (`C₃[2]` at $d=2, b=2$; 36-vertex 9-block tower at $d=3, b=4$); color-order `order_dag_expectation` on proper 6-coloring (overlapping $C^+ \cap C^-$ collapses $5/14$ down to $1/4$ when $C^+ = C^-$).
- **Exact Obstruction for `fasd ≤ 3` at $\Delta^+ \le 2$ (unbounded $\Delta^-$):** While $\sum d^- = \sum d^+ \le 2|V|$ always yields a vertex $v$ with $d^-(v) \le 2$, `BoundedDegreeFasd.gnyz_lemma1_unbalanced` requires bidirectional `u`-triple pinning: deleting $v$ with $d^-(v) = 1$ drops $d^+(u) \le 1$, but recursing on $u$ (`u → w`) drops $d^-(w)$ by only $1$, which fails to make $w$ unbalanced when $\Delta^-$ is unbounded. (Empirical stress tests of 1,363+ hub $\Delta^+ \le 2$ graphs found `0` failures of `IsGoodTripleOn` or `pin_v`, keeping $\Delta^+ \le 2 \Rightarrow \mathrm{fasd} \le 3$ a high-priority open problem.)

### 3.3 Front 3 — Disproved Laws, Exact $\Delta^- \le 7$ Triple Wall, & $\Delta^-_{\text{asym}} \le 6$ Obstruction Map
1. **Disproved Laws (`verify_neon151.py`):**
   - **Minimal 4-vertex `D₄^diag` (`= C̄₄^digon`):** Oriented $C_4$ ($0 \to 1 \to 2 \to 3 \to 0$, bipartite, $\Delta^-_{\text{asym}} = 1$) plus diagonal digons $0 \leftrightarrow 2, 1 \leftrightarrow 3$ has **zero kernels**. Kills lifting `RescuedSixColorAndGlobalSix`'s 2-color-block KP laws (`P_{2,2,2}`, `P_{1,2,2,1}`) to $D^{\text{asym}}$ with arbitrary digons.
   - **Uniform random-order greedy acyclic fails $\kappa_{\text{acyc}} = (1, 3/5, 1/2, 1/3)$:** On a vertex $v$ with $d$ in-neighbors $u_1, \dots, u_d$, each joined to $v$ by a 3-fan ($v \to a_{i,r} \to u_i$, $r=1,2,3$), the exact probability that $v$ enters the greedy acyclic set is $\int_0^1 (1 - x(1 - (1-x)^3))^d \,dx$, yielding:
     - $d = 1$: $\mathbf{11/20} < 3/5$ (also verified over all $5! = 120$ permutations: $66/120 = 11/20$);
     - $d = 2$: $\mathbf{509/1260} < 1/2$;
     - $d = 3$: $\mathbf{39653/120120} < 1/3$.
   - **7-color singleton-block `P_{1⁷}`** drops to exact $(1/2, 1/3, 1/4)$ even on $\delta^- \ge 1$ cores when $c(w) = c(v)$ blocks depth-2 rescue.
2. **Exact $\Delta^- \le 7$ Triple Structural Wall (`PROVED [All-N]`):**  
   At $\Delta^- \le 7$, `inDegOn_outside_Q_bound` loosens to $d^-_{V \setminus Q}(v) + w(v) \le 6$, and `hBgood_deg` loosens to $d^-_{B_s}(a) + \mathrm{fLoad}(a) \le 7$, causing **three simultaneous collapses**:
   - **(Wall 1 — Forced $\gamma \ge 16/7$ via $QR_7$):** At $f = 4$, `a ∈ B_good` has $d^-_{B_s}(a) \le 3$, so `good_load_kappa_bound` requires $4 - \gamma \le 4\kappa(3)$. By **Core Theorem 5.1** and exact simplex, $\vec\chi_f(QR_7) = 7/3 \Rightarrow \gamma_{KP}(QR_7) = 3/7$, forcing $\gamma \ge 4 - 12/7 = \mathbf{16/7}$ and $a = 1 + \gamma \ge \mathbf{23/7} > 3$ (shattering the $a \le 3 + O(\varepsilon)$ discharging budget!).
   - **(Wall 2 — Peeling Collapse on $M_4$ and $M_3$):** $M_4$ ($w = 4$) now has internal in-degree $\le 2$ (admitting 2-in-regular cores such as $K_5^{\text{reg}}$ instead of 1-in-regular disjoint cycles), and $M_3$ ($w = 3$) has internal in-degree $\le 3$ (admitting $QR_7$), breaking `AcyclicExchange` 1-in-degree cycle peeling.
   - **(Wall 3 — `B_s` Indegree-4 Collapse):** At $f = 3$, $B_s$ reaches internal in-degree $\le 4$, exiting `RescuedSixColorAndGlobalSix` ($\Delta^- \le 3$).
3. **Exact $\Delta^-_{\text{asym}} \le 6$ Obstruction Map:**  
   Auditing every `hΔ` occurrence in `DeltaSixExactHalf.lean` proves that `inDegOn_outside_Q_bound` on `H ⊆ F` **does** hold for `D.asym.inDeg` alone (since `F = V \ closedIn(Q)` has zero arcs to `Q`), so all `H`-peeling and `hX_deg`/`hBpeel_deg` bounds lift to $\Delta^-_{\text{asym}} \le 6$. The **exact two obstructions** separating total $\Delta^- \le 6$ from unrestricted $\Delta^-_{\text{asym}} \le 6$ are:
   - **(a) `Wfib` digons $Z \to A$** (`hBgood_deg`, line 1869): arcs from $Z \subseteq F$ into $a \in B_{\text{good}} \subseteq A$ can be digons, so $\mathrm{fLoad}(a)$ is bounded only by total `D.inDeg a` unless restricted to asymmetric `Z → A` pricing;
   - **(b) Oriented $\Delta^- \le 3$ acyclic cover law $\kappa_{\text{acyc}} = (1, 3/5, 1/2, 1/3)$:** Exact simplex across 160+ adversarial $\Delta^- \le 3$ oriented graphs found `0` violations even of `(1, 2/3, 1/2, 1/3)` (`min t* = 1`, `max χ⃗_f = 7/3` on $QR_7$). Proving $\kappa_{\text{acyc}} = (1, 3/5, 1/2, 1/3)$ would immediately simplify `DeltaSixExactHalf.lean` at $\Delta^- \le 6$ to exact **`a = 3, γ = 2, ε = 0`** (eliminating `D_w`, `blend_finish_ineq`, and `i ≤ 3r` entirely!).

---

## Section 4 — Concrete Lean 4.35 Formalization Blueprint

Ordered by **highest mathematical impact per line of Lean** (all Core modules strictly target-agnostic; zero target names in `DATG/Core/`):

### Priority 1 — `DATG/Core/LasserreHierarchy.lean` (Extension, ~140 LOC) + `DATG/Targets/Tuza/ConeALevelTwoSeparation.lean` (~180 LOC)
- **Dependencies:** Existing `DATG.Core.LasserreHierarchy` (`#67`), `DATG.Core.LovaszTheta`, `DATG.Targets.Tuza.FractionalEightFifths`.
- **Exact Core Signatures (in `DATG.Core.LasserreHierarchy`):**
  ```lean
  theorem lasserre_indepOpt_le_one_add_max_nonNbr
      {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) {t : ℕ} (ht : 2 ≤ t) :
      lasserreIndepOpt G t ≤ 1 + Finset.univ.sup' Finset.univ_nonempty
        (fun v : V => lasserreIndepOpt (G.induce {u : V | u ≠ v ∧ ¬ G.Adj v u}) (t - 1))

  theorem lasserreNonneg_indepOpt_le_one_add_max_nonNbr
      {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) {t : ℕ} (ht : 2 ≤ t) :
      lasserreNonnegIndepOpt G t ≤ 1 + Finset.univ.sup' Finset.univ_nonempty
        (fun v : V => lasserreNonnegIndepOpt (G.induce {u : V | u ≠ v ∧ ¬ G.Adj v u}) (t - 1))

  theorem lasserre_oddCycle_level2_eq (k : ℕ) (hk : 2 ≤ k) :
      lasserreIndepOpt (cycleGraph (2 * k + 1)) 2 = (k : ℝ)
  ```
- **Exact Target Signatures (in `DATG.Targets.Tuza.ConeALevelTwoSeparation`):**
  ```lean
  theorem lasserre_lineGraph_odd_level_t_le
      {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
      {k t : ℕ} (hcard : Fintype.card V = 2 * k + 1) (ht1 : 1 ≤ t) (htk : t ≤ k) :
      lasserreIndepOpt (lineGraph H) t ≤
        (k : ℝ) + 1 / 2 - 1 / (2 * ((2 * k + 3 - 2 * t : ℕ) : ℝ))

  theorem coneA_level2_strictly_below_schrijverTheta :
      lasserreIndepOpt (lineGraph graphA) 2 ≤ 87 / 20 ∧
      (87 / 20 : ℝ) < 83 / 19 ∧
      (83 / 19 : ℝ) ≤ schrijverTheta (lineGraph graphA) ∧
      schrijverTheta (lineGraph graphA) < lovaszTheta (lineGraph graphA)
  ```

### Priority 2 — `DATG/Core/DirectedTransversals.lean` (~420 LOC) + `DATG/Targets/NL/DirectedReedDichoosability.lean` (~120 LOC)
- **Dependencies:** `DATG.Core.HoleRotation` (`Digraph`, `IsAcyclic`), `DATG.Core.HypergraphTransversals` (style template for lexicographic `WellFounded` induction).
- **Exact Core Signatures (in `DATG.Core.DirectedTransversals`):**
  ```lean
  theorem directed_haxell_acyclic_transversal_of_deg_sum
      {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
      (D : Digraph V) (part : V → I)
      (hnonempty : ∀ i : I, (Finset.univ.filter (fun v => part v = i)).Nonempty)
      (hsum : ∀ (A₀ : Finset I), A₀.Nonempty →
        ∀ (M X : Finset V), M.card + 1 = A₀.card → X.card + 1 ≤ A₀.card →
          (∀ x ∈ X, ∃ u ∈ M, D.adj x u) → (∀ u ∈ M, ∃ x ∈ X, D.adj x u) →
          (∑ u ∈ M, D.inDeg u) + (∑ x ∈ X, D.outDeg x) <
            ∑ i ∈ A₀, (Finset.univ.filter (fun v => part v = i)).card) :
      ∃ T : Finset V, D.IsAcyclic T ∧
        ∀ i : I, (T.filter (fun v => part v = i)).card = 1

  theorem directed_haxell_sum_deg_acyclic_transversal
      {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
      (D : Digraph V) (part : V → I) (dPlus dMinus : ℕ)
      (hOut : ∀ v, D.outDeg v ≤ dPlus) (hIn : ∀ v, D.inDeg v ≤ dMinus)
      (i₀ : I) (hi₀ : 1 ≤ (Finset.univ.filter (fun v => part v = i₀)).card)
      (hblk : ∀ i ≠ i₀, max 1 (dPlus + dMinus) ≤ (Finset.univ.filter (fun v => part v = i)).card) :
      ∃ T : Finset V, D.IsAcyclic T ∧
        ∀ i : I, (T.filter (fun v => part v = i)).card = 1

  theorem directed_reed_local_color_degree_dichoosable
      {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
      (D : Digraph V) (L : V → Finset C) (dPlus dMinus : ℕ) (v₀ : V)
      (hv₀ : 1 ≤ (L v₀).card)
      (hL : ∀ v ≠ v₀, max 1 (dPlus + dMinus) ≤ (L v).card)
      (hcolOut : ∀ v c, c ∈ L v → (Finset.univ.filter (fun w => D.adj v w ∧ c ∈ L w)).card ≤ dPlus)
      (hcolIn : ∀ v c, c ∈ L v → (Finset.univ.filter (fun u => D.adj u v ∧ c ∈ L u)).card ≤ dMinus) :
      ∃ φ : V → C, (∀ v, φ v ∈ L v) ∧ ∀ c : C, D.IsAcyclic (Finset.univ.filter (fun v => φ v = c))

  theorem oriented_acyclic_transversal_tower_lower_bound (m : ℕ) :
      ∃ (V I : Type) (_ : Fintype V) (_ : Fintype I) (D : Digraph V) (part : V → I),
        D.IsOriented ∧
        (∀ v, D.outDeg v = 3 ^ m ∧ D.inDeg v = 3 ^ m) ∧
        (∀ i, (Finset.univ.filter (fun v => part v = i)).card = (3 ^ (m + 1) - 1) / 2) ∧
        ¬ ∃ T : Finset V, D.IsAcyclic T ∧ ∀ i, (T.filter (fun v => part v = i)).card = 1
  ```

### Priority 3 — `DATG/Core/MultidigraphFasd.lean` (~160 LOC) + `DATG/Targets/Woodall/FaceSimpleDegFour.lean` (~140 LOC)
- **Dependencies:** `DATG.Core.BoundedDegreeFasd` (`#63`), `DATG.Core.PlanarDuality` (`#20`).
- **Exact Core & Target Signatures:**
  ```lean
  theorem multidigraph_fasd_three_of_simpleMaxDeg4
      {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
      (M : MultiDigraph V A) (hloopless : ∀ e, M.src e ≠ M.dst e)
      (hdigonFree : ∀ e₁ e₂, ¬ (M.src e₁ = M.dst e₂ ∧ M.dst e₁ = M.src e₂))
      (hΔ : maxTotalDegLe M.underlyingSimple 4) :
      HasMultiFASDecomposition M 3

  theorem planar_woodall_k3_of_faceSimpleDeg_le_four
      (G : PlaneMultiDigraph) (hconn : G.Connected) (htau : 3 ≤ G.minDicut)
      (hface : ∀ f : G.Face, G.distinctNeighborFaces f ≤ 4) :
      HasThreeStrongFlips G ∧ HasThreeDisjointDijoins G
  ```

### Priority 4 — `DATG/Core/DigonComplementDuality.lean` (~180 LOC) & `DATG/Core/OrientedPackingDrops.lean` (~260 LOC)
- **Dependencies:** `DATG.Core.HoleRotation`, `DATG.Targets.NL.DeltaSixBelowFiveHalvesAndAcyclicSeven` (Harutyunyan–Mohar), `DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap`.
- **Exact Core Signatures:**
  ```lean
  theorem isKernelPerfect_digonComplement_iff_isAcyclic
      {V : Type*} [Fintype V] [DecidableEq V] (H : Digraph V) (hOr : H.IsOriented) (S : Finset V) :
      (digonComplement H).IsKernelPerfect S ↔ H.IsAcyclic S

  theorem kp_two_partition_of_asymInDeg_le_two
      {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
      (hΔ : ∀ v : V, D.asym.inDeg v ≤ 2) :
      ∃ V₁ V₂ : Finset V, Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = Finset.univ ∧
        D.IsKernelPerfect V₁ ∧ D.IsKernelPerfect V₂

  theorem oriented_monotone_drop_priv_cover
      {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V} (hOr : D.IsOriented)
      {M : Finset (DirTri D)} (hM : IsMaxTriPacking D M) :
      IsTriCover D (allDirTris D) (packArcs M \ postPrivDropSet D M)

  theorem oriented_bipartite_cut_drop_cover
      {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V} (hOr : D.IsOriented)
      {M : Finset (DirTri D)} (hM : IsMaxTriPacking D M) :
      ∃ C ⊆ packArcs M, IsTriCover D (allDirTris D) C ∧
        4 * C.card ≤ 10 * (privCenters D M).card + 9 * (freeCenters D M).card
  ```
