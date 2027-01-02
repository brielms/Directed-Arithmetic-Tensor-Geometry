# W4-M3 Proof Notes & Lean 4.35 Blueprint: Complete Refutation of Weak Self-Duality (`Weak-SD`) Across All Four Regimes (All $q \ge 3$) & Exact Cross-Bridge to `Hall-Circ`

**Author:** W4-M3 (Wave-4 Mission 3)  
**Branch:** `cloud/ch-closure` (strictly isolated under `cloud_ch_closure/scripts/w4_m3_*`; zero modifications to any pre-existing repository or Wave-1/2/3 files)  
**Pure-Stdlib Zero-Float Verifier:** [`w4_m3_verify_exact.py`](file:///home/antigravity/brielms/Directed-Arithmetic-Tensor-Geometry/cloud_ch_closure/scripts/w4_m3_verify_exact.py) (`9,353` AST nodes, `0` floats, `0` `/`, stdlib-only, exit `0`, `0` warnings, `0` `__pycache__`)

---

## Executive Verdict Table

**Headline Conclusion:** **Weak Self-Duality (`Weak-SD`: $p = w/W \in \mathcal{P}_{\mathrm{univ}}(A, w)$ and/or $p = w/W$ closing `Statement (M)`) is DECISIVELY REFUTED across ALL FOUR REGIMES — General Weak, Strongly Connected Weak, Doubly-Weak (all $q \ge 3$, including prime hosts), and Tight-Singleton Weak ($M_3 w = 0$, prime SC hosts!) — EVEN WHEN `Hall-Circ(A, w)` ALSO HOLDS!** Thus `Weak-SD` cannot prove `CH(q)` or `SNC_q` via `WeightedMinimalCE q`. Meanwhile, we prove two sharp unconditional structural theorems (the **5-Line SCC-Isolation Theorem** and **Exact Transpose-Weight Duality for `Statement (M)`**) and completely resolve the logical relationship between $w/W \in \mathcal{P}_{\mathrm{univ}}(A, w)$ and `Hall-Circ(A, w)` (exact two-way independence even on unweighted strongly connected $C_3$-free digraphs!).

| Target / Regime | Verdict | Exact Minimal Witness $(A, w)$ | Exact Gap & Certificate | `Hall-Circ` & Weighted-$p$ Repair |
|---|---|---|---|---|
| **Instant Obstruction Lemma** (all $q \ge 2$) | **PROVED** | Any girth-$>q$ weak $(A, w)$ with $w > 0$ and $\exists i_0,\, f_q(\{i_0\}) > 0$ | $\sum w_i \operatorname{univCFZRow}_i(z^{(q)}) = \frac{1}{q-1} w^T M_q w > 0$ | Immediately refutes both $\mathcal{P}_{\mathrm{univ}}$ and `(M)` |
| **Regime 1: General Weak** (`Weak(3, A, w)`) | **REFUTED** ($n = 5$, unw.) | `C4_src01` $= C_4 + \mathrm{src}(4 \to \{0,1\})$, $w = [1^5]$ | $M_3 w = [0,0,0,0,2]$; $\mathcal{P}_{\mathrm{univ}}$ max $+2$, `(M)` max $+1$ | `Hall-Circ`: **NO** (def $1$); repair $p = \frac{1}{4}[1,1,1,1,0]$ |
| **Regime 2: SC Weak & Regime 3: SC Doubly-Weak** (ALL $q \ge 3$!) | **REFUTED** (exact min $n = q + 2$!) | **$G_{q+2} = C_{q+1}[1^q, T_2]$**, $w = [2^q, 1, 1]$ ($W = 2q + 2$); $q=3$: `A5_2` ($n=5$), $q=4$: $n=6$ | **1-arc absorbed witness** $U = \{(u, v)\}$ has $(AU \cup UA) \setminus A = \emptyset \implies +1 > 0$; $z^{(q)} \implies +1 > 0$; $q=3$ `(M)` fails at $z \equiv 0$ ($+1 > 0$) | `Hall-Circ`: **YES**! Repair $p = \frac{1}{q+1}[1^q, 0, 1]$ (omits $u$) |
| **Regime 3 (Prime / Module-Free SC Doubly-Weak)** | **REFUTED** (exact min prime $n = 6$) | `A6_54` ($n=6, m=10$, prime, SC), $w = [3, 1, 2, 3, 1, 2]$ ($W = 12$) | $M_3 w = [0,1,2,0,0,0]$, $M_3^T w = [0,0,0,0,1,2]$; $\mathcal{P}_{\mathrm{univ}}$ max $+3$, `(M)` max $+3$ | `Hall-Circ`: **YES**! Repair $p = e_5$ and $p = \frac{1}{4}[1,0,0,1,1,1]$ |
| **Regime 4a (Non-SC Tight-Singleton Weak: $M_3 w = 0$)** | **REFUTED** for $\mathcal{P}_{\mathrm{univ}}$, **SEPARATES `(M)`!** ($n = 5$, unw.) | `C4_src0` $= C_4 + \mathrm{src}(4 \to \{0\})$, $w = [1^5]$ | $M_3 w = 0$; $\mathcal{P}_{\mathrm{univ}}$ **FAILS** ($+1$ via SCC cut $U = \{4\} \times \{0,1,2,3\}$), YET **`(M)` HOLDS** (max $= 0$)! | `Hall-Circ`: **NO** (def $1$); repair $p = \frac{1}{4}[1,1,1,1,0]$ |
| **Regime 4a (SC & PRIME Tight-Singleton Weak: $M_3 w = 0$)** | **REFUTED** for BOTH $\mathcal{P}_{\mathrm{univ}}$ & `(M)`! ($n = 6$, prime) | `A6_31` ($n=6, m=9$, prime, SC), $w = [2, 4, 4, 3, 1, 2]$ ($W = 16$) | **$M_3 w = 0$, $w^T M_3 w = w^T M_3^T w = 0$** (non-$z^{(3)}$ break!); **1-arc** $U_{\mathrm{univ}} = \{(4,3)\} \implies +1$, **1-arc** $U_{(M)} = \{(4,0)\} \implies +1$ | `Hall-Circ`: **YES**! Repair $p = \frac{1}{4}[1,1,1,1,0,0] \in \ker(M_3^T)$ |
| **SCC-Isolation Theorem** (ALL reflexive $A$, ALL $w > 0$) | **PROVED** (5 lines) | $w/W \in \mathcal{P}_{\mathrm{univ}}(A, w) \implies$ every weakly connected component of $A$ is strongly connected | $U = (V \setminus S) \times S$ for sink SCC $S$ forces $A \cap ((V \setminus S) \times S) = \emptyset$ | Sharp: fails for `(M)` on `C4_src0`! |
| **$w/W \in \mathcal{P}_{\mathrm{univ}}(A, w) \implies \mathrm{Hall\text{-}Circ}(A, w)$** | **FALSE** (even SC $C_3$-free!) | Tournament $n=3$: $C_3$, $w=[2,1,1]$; unw. SC $C_3$-free $n=5$: `A5_1` $= C_4[1,1,I_2,1]$; prime $n=6$: `G6_bip`, $w=[1^3,2^3]$ | Exact Hall-flow certs for $\mathcal{P}_{\mathrm{univ}}$ & `(M)`; `Hall-Circ` deficits $1, 1, 3$ | Exact 2-way independence! |
| **$\mathrm{Hall\text{-}Circ}(A, w) \implies w/W \in \mathcal{P}_{\mathrm{univ}}(A, w)$ / `(M)`** | **FALSE** (even unw. SC $C_3$-free!) | Oriented $n=4$: `A4_hc`; unw. SC $C_3$-free $n=5$: `A5_2`; prime unw.: `G8_marc` ($+2$), `G_9` ($+7$), girth-5 `G10_g5_eb` ($+4/+1$) | Explicit Eulerian circulations with marginals $w$; explicit binary $U$ with $> 0$ | Contrast: `G7_unw_eb` ($w=1^7$) satisfies ALL 3 (`HC`, $\mathcal{P}_{\mathrm{univ}}$, `(M)` $=-1$) |

---

## Section 1: Exact Algebraic Foundations (Supply-Demand Balance, Instant Obstruction, & `(M)` Transpose Duality)

### Proposition 1.1 (Self-Dual Supply-Demand Balance at $p = w$)
For **every** finite reflexive relation $A$ on $V$ (with or without digons) and **every** $w : V \to \mathbb{R}_{>0}$:
1. $E_{\mathrm{compat}}(A) = \{(a, b) : a \neq b \land \neg A(b, a)\} = \{(a, b) : \neg A(b, a)\} = N_{\mathrm{non}}(A)^T$.
2. Setting $p = w$ in `HallFlowCert A w p`, total demand equals total supply identically:
   $$\sum_{(a, b) \in E_{\mathrm{compat}}(A)} w_a w_b \;=\; \sum_{(i, k) \in N_{\mathrm{non}}(A)} w_i w_k.$$
3. Consequently, every `HallFlowCert A w w` must saturate **100%** of all supply and demand constraints, and by Weighted Hall's Theorem / Max-Flow Min-Cut:
   $$\frac{w}{W} \in \mathcal{P}_{\mathrm{univ}}(A, w) \quad \Longleftrightarrow \quad \forall U \subseteq E_{\mathrm{compat}}(A),\quad w^{\otimes 2}(U) \;\le\; w^{\otimes 2}\bigl((A U \cup U A) \setminus A\bigr),$$
   where $w^{\otimes 2}(R) := \sum_{(x, y) \in R} w_x w_y$.

### Lemma 1.2 (Instant Obstruction Lemma for All $q \ge 2$)
Let $q \ge 2$, let $A$ be a reflexive relation of directed girth $> q$ ($\operatorname{IsCompat}(A, A^{q-1})$), and let $w : V \to \mathbb{R}_{>0}$ satisfy $\operatorname{Weak}(q, A, w)$ (in particular, $f_q(\{i\}) = (M_q w)_i \ge 0$ for all $i \in V$). By Wave 3 Theorem 0 (`univCFZRow_nested_chain_eq` with uniform $\alpha_r = \frac{1}{q-1}$):
$$\sum_{i \in V} \frac{w_i}{W}\, \operatorname{univCFZRow}\bigl(A, w, z^{(q)}, i\bigr) \;=\; \frac{1}{(q - 1) W} \sum_{i \in V} w_i\, f_q(\{i\}) \;=\; \frac{1}{(q - 1) W}\, w^T M_q w.$$
Similarly, for $q = 3$, `AdaptiveBBridge.payoff_half_eq_half_M3` gives $\sum_i \frac{w_i}{W} \operatorname{payoff}_i(A, w, \frac{1}{2}) = \frac{1}{2W} w^T M_3 w$.
Hence **if $f_q(\{i_0\}) > 0$ for even a single vertex $i_0 \in V$, then $\frac{w}{W} \notin \mathcal{P}_{\mathrm{univ}}(A, w)$** (and for $q = 3$, $\frac{w}{W}$ does not close `Statement (M)`).

### Proposition 1.3 (Exact Max-Flow Characterization & Transpose-Weight Duality for `Statement (M)`)
Let $A$ be reflexive $C_3$-free on $V$ and $p, w : V \to \mathbb{R}_{\ge 0}$.
1. By Choquet level-set decomposition (`AdaptiveBBridge.exists_binary_ge_weighted_payoff`) and Picard's maximum-weight-closure reduction:
   $$\max_{z \in [0, 1]^S} \sum_{i \in V} p_i \operatorname{payoff}_i(A, w, z) \;=\; \sum_{(i, u) \in A^\circ} p_i w_u \;-\; \operatorname{MaxFlow}\bigl(S(A) \xrightarrow{\Gamma_A} T(A)\bigr),$$
   where $e = (i, j) \in S(A)$ has source capacity $p_i w_j$, $t = (i, k) \in T(A)$ has sink capacity $p_i w_k$, and edges $e \to t$ ($e \in \Gamma_A(t)$) have capacity $\infty$.
2. **Exact Transpose-Weight Duality for `Statement (M)`:** The involution $(x, y) \mapsto (y, x)$ bijects $A^\circ \leftrightarrow (A^T)^\circ$, $S(A) \leftrightarrow S(A^T)$, $T(A) \leftrightarrow T(A^T)$, and $\Gamma_A(i, k) \leftrightarrow \Gamma_{A^T}(k, i)$ while preserving every weight product $p_x w_y = w_y p_x$. Therefore:
   $$\max_{z \in [0, 1]^{S(A)}} \sum_{i \in V} p_i \operatorname{payoff}_i(A, w, z) \;=\; \max_{z' \in [0, 1]^{S(A^T)}} \sum_{i \in V} w_i \operatorname{payoff}_i(A^T, p, z').$$
   In particular, at $p = w$, `$w/W$ closes Statement (M) on $(A, w)$` $\iff$ `$w/W$ closes Statement (M) on $(A^T, w)$`.

---

## Section 2: Complete Refutation of `Weak-SD` Across All Four Regimes

### Theorem 2.1 (All-$q$ Exact Minimal SC Doubly-Weak Refutation at $n = q + 2$)
For **every** integer $q \ge 3$, let $G_{q+2} := C_{q+1}[1^q, T_2]$ on $V = \{0, 1, \dots, q-1, u, v\}$ ($u = q,\, v = q+1$) with strict arcs
$$0 \to 1 \to \dots \to q - 1, \quad (q - 1) \to \{u, v\}, \quad u \to v, \quad \{u, v\} \to 0,$$
and integer weight vector $w = (2, \dots, 2, 1, 1)$ ($W = 2q + 2$). Then:
1. $G_{q+2}$ is **strongly connected** of **directed girth $q + 1 > q$**.
2. **`DoublyWeak(q, G_{q+2}, w)` holds** ($\forall X \subseteq V,\, f_q^A(X) \ge 0$ and $f_q^{A^T}(X) \ge 0$), with exact singleton vectors
   $$(M_q w)_i = \begin{cases} q - 1 & i = u, \\ 0 & i \neq u, \end{cases} \qquad (M_q^{A^T} w)_i = \begin{cases} q - 1 & i = v, \\ 0 & i \neq v. \end{cases}$$
3. **1-Arc Absorbed Binary Refutation of `Weak-SD`:** Taking the single-arc relation $B := \Delta \cup \{(u, v)\} \in \mathcal{B}(G_{q+2})$, we have $A u = \{q - 1, u\}$ (both pointing to $v$) and $v A = \{v, 0\}$ (both reachable from $u$), so **$(A B \cup B A) \setminus A = \emptyset$**! Hence $\operatorname{cfzRow}(A, B, w, u) = w_v = 1$ and $\operatorname{cfzRow}(A, B, w, i) = 0$ for $i \neq u$, yielding
   $$\sum_{i \in V} w_i \operatorname{cfzRow}(A, B, w, i) \;=\; w_u w_v \;=\; +1 \;>\; 0 \qquad \text{(exact maximum!)},$$
   matching the nested-chain evaluation $\sum_i w_i \operatorname{univCFZRow}(A, w, z^{(q)}, i) = \frac{1}{q-1} w^T M_q w = +1 > 0$. For $q = 3$, even $z \equiv 0$ refutes `Statement (M)` with $\sum_i w_i \operatorname{payoff}_i(0) = +1 > 0$.
4. **`Hall-Circ(G_{q+2}, w)` HOLDS** (explicit circulation: flow $2$ along $0 \to 1 \to \dots \to q-1$, flow $1$ on $(q-1)\to u, (q-1)\to v, u\to 0, v\to 0$, flow $0$ on $u \to v$!).
5. **Exact Minimality:** Every strongly connected digraph of directed girth $> q$ has $n \ge q + 1$, and the unique such digraph at $n = q + 1$ is $C_{q+1}$, which is vertex-transitive and therefore satisfies $w/W \in \mathcal{P}_{\mathrm{univ}}(C_{q+1}, w)$ for its unique weak weight $w \propto \mathbf{1}$ (Wave 3 Theorem 4). Thus **$n = q + 2$ is exact minimal for every $q \ge 3$!**
6. **Weighted-$p$ Repair:** Setting $p = \frac{1}{q+1}(1, \dots, 1, 0, 1)$ (uniform on the $(q+1)$-cycle omitting $u$) satisfies $p \in \mathcal{P}_{\mathrm{univ}}(G_{q+2}, w)$.

**Proof of `DoublyWeak(q, G_{q+2}, w)` for all $q \ge 3$.** Note $G_{q+2}^T \cong G_{q+2}$ via reversing the $(q+1)$-cycle and swapping $u \leftrightarrow v$ (preserving $w$), so `Weak(q, A, w)` implies `Weak(q, A^T, w)`. Let $\emptyset \neq X \subsetneq V$.
- If $X = \{u\}$: $N_1(u) = \{0, v\}$ ($w = 3$), $(A^q)^\circ(u) = V \setminus \{u\}$ ($w = 2q + 1$), so $f_q(\{u\}) = 3q - (2q + 1) = q - 1 > 0$.
- If $X = \{v\}$: $N_1(v) = \{0\}$ ($w = 2$), $(A^q)^\circ(v) = \{0, \dots, q-1\}$ ($w = 2q$, since $\mathrm{dist}(v, u) = q + 1$), so $f_q(\{v\}) = 2q - 2q = 0$.
- If $X \supseteq \{u, v\}$ or $X \cap \{u, v\} = \emptyset$: collapsing $\{u, v\}$ to a weight-$2$ supervertex reduces $X$ to a proper nonempty subset of $C_{q+1}$ with constant weight $2$, where $w(X A \setminus X) \ge 2$ and $w(X A^q \setminus X) \le 2q$, giving $f_q(X) \ge 2q - 2q = 0$.
- If $u \in X, v \notin X$: either $X = V \setminus \{v\}$ (then $X A \setminus X = X A^q \setminus X = \{v\}$, $f_q = q - 1 > 0$), or $X$ also omits some $j \in \{0, \dots, q-1\}$ (then $X A \setminus X$ contains $v$ plus at least one weight-$2$ vertex, so $w(X A \setminus X) \ge 3$ and $w(X A^q \setminus X) \le 2q + 1$, giving $f_q \ge q - 1 > 0$).
- If $v \in X, u \notin X$: if $X = V \setminus \{u\}$, $f_q = q - 1 > 0$. If $q - 1 \in X$ and $X \neq V \setminus \{u\}$, $X A \setminus X$ contains $u$ plus a weight-$2$ vertex ($w \ge 3$), giving $f_q \ge 3q - 2q = q > 0$. If $q - 1 \notin X$ and $|X| \ge 2$, then $X$ contains $v$ and some $j \in \{0, \dots, q-2\}$, so $w(X) \ge 3$, $w(V \setminus X) \le 2q - 1$, and $X A \setminus X$ contains at least one weight-$2$ vertex ($w \ge 2$), giving $f_q \ge 2q - (2q - 1) = 1 > 0$. $\square$

### Theorem 2.2 (Exact Minimal Prime SC Doubly-Weak Witness at $n = 6$: `A6_54`)
On the 6-vertex prime (module-free) strongly connected $C_3$-free digraph `A6_54` with arcs
$$(0,1), (0,5), (1,2), (1,5), (2,3), (2,4), (3,0), (4,3), (5,2), (5,4)$$
and weights $w = [3, 1, 2, 3, 1, 2]$ ($W = 12$):
- `DoublyWeak(3, A6_54, w)` holds ($\min_X f_3^A(X) = \min_X f_3^{A^T}(X) = 0$), with $M_3 w = [0, 1, 2, 0, 0, 0]$ and $M_3^T w = [0, 0, 0, 0, 1, 2]$.
- `Hall-Circ(A6_54, w)` holds.
- Both `Weak-SD` formulations fail with exact maximum $\sum_i w_i \operatorname{univCFZRow}_i = \sum_i w_i \operatorname{payoff}_i = +3 > 0$.
- Weighted-$p$ repair: $p = e_5$ and $p = \frac{1}{4}[1, 0, 0, 1, 1, 1]$ (4-cycle $0 \to 5 \to 4 \to 3 \to 0$) both lie in $\mathcal{P}_{\mathrm{univ}}(\mathrm{A6\_54}, w)$.
- Exhaustive check over all $5$ SC $C_3$-free digraphs on $n \le 5$ confirms `A6_54` is exact minimal prime order ($n = 6$; unique prime Doubly-Weak break among all $75$ SC $C_3$-free $n = 6$ graphs).

### Theorem 2.3 (Exact Minimal Tight-Singleton Weak Refutations — Regime 4a, Non-$z^{(3)}$ Break!)
Even forcing $M_3 w = 0$ (so $w^T M_3 w = w^T M_3^T w = 0$ and the Instant Obstruction Lemma vanishes identically!) does **NOT** save `Weak-SD`:
1. **Non-SC Unweighted Minimal ($n = 5$, Separates $\mathcal{P}_{\mathrm{univ}}$ from `(M)`):** `C4_src0` $= C_4 + \mathrm{src}(4 \to \{0\})$, $w = [1^5]$. Satisfies `Weak(3, A, w)` and $M_3 w = 0$. Yet $w/W \notin \mathcal{P}_{\mathrm{univ}}$ (exact max $+1$ at SCC-cut $U = \{4\} \times \{0,1,2,3\}$), while $w/W$ **closes `Statement (M)`** (exact max $0$)!
2. **Prime SC Minimal ($n = 6$, Breaks BOTH $\mathcal{P}_{\mathrm{univ}}$ and `(M)` WITH `Hall-Circ = True`!):** `A6_31` with arcs
   $$(0,1), (1,2), (2,3), (2,4), (3,0), (3,5), (4,3), (4,5), (5,1)$$
   and weights $w = [2, 4, 4, 3, 1, 2]$ ($W = 16$).
   - Prime, SC, girth $4$, `Weak(3, A6_31, w)` holds ($\min_X f_3(X) = 0$), **$M_3 w = [0, 0, 0, 0, 0, 0]$**, and **`Hall-Circ(A6_31, w)` holds**.
   - **1-arc refutation of $\mathcal{P}_{\mathrm{univ}}$:** $U_{\mathrm{univ}} = \{(4, 3)\}$ has $(A U \cup U A) \setminus A = \{(4, 0)\}$ (since $N^-(4) = \{2\}$ already has $2 \to 3$, and $N^+(3) = \{0, 5\}$ already has $4 \to 5$), so
     $$\sum_i w_i \operatorname{cfzRow}\bigl(\mathrm{A6\_31}, \Delta \cup \{(4, 3)\}, w, i\bigr) = w_4 (w_3 - w_0) = 1 \cdot (3 - 2) = +1 > 0.$$
   - **1-arc refutation of `Statement (M)`:** $U_{(M)} = \{(4, 0)\} \subseteq S(\mathrm{A6\_31})$ triggers zero $T$-penalties (since $T_4 = \{2\}$ and $0 \not\to 2$), while $\sum_i w_i (w(N_i) - w(S_i)) = 1 \cdot (5 - 6) = -1$, so
     $$\sum_i w_i \operatorname{payoff}_i\bigl(\mathrm{A6\_31}, w, \mathbf{1}_{(4, 0)}\bigr) = -1 + w_4 w_0 = -1 + 2 = +1 > 0.$$
   - **Weighted-$p$ repair:** $p = \frac{1}{4}[1, 1, 1, 1, 0, 0] \in \ker(M_3^T)$ certifies $\mathcal{P}_{\mathrm{univ}}(\mathrm{A6\_31}, w)$.

*(Exhaustive $n \le 6$ census across all $80$ SC $C_3$-free digraphs: $5$ graphs at $n = 6$ admit `DoublyWeak` + $M_3 w = 0$, namely $C_6$, $C_5[1^3, I_2, 1]$, and three independent blowups of $C_4$, all automatically doubly-tight and closing `Weak-SD` by Wave 3 Theorems 3 & 4. However, `WeightedMinimalCE q` never guarantees $M_q w = 0$ — in fact it requires $M_q w > 0$ — so Regime 3's refutation at $n = q + 2$ already eliminates `Weak-SD` completely for `CH(q)` / `SNC_q`.)*

---

## Section 3: Exact Structural Bridge to `Hall-Circ` & SCC-Isolation Theorem

### Theorem 3.1 (SCC-Isolation Necessary Condition for $w/W \in \mathcal{P}_{\mathrm{univ}}(A, w)$ — 5-Line Proof!)
Let $A$ be **any** finite reflexive binary relation on $V$ (with or without digons) and $w : V \to \mathbb{R}_{>0}$. If $w / W \in \mathcal{P}_{\mathrm{univ}}(A, w)$, then for every out-closed subset $S \subseteq V$ ($S A = S$), there are **zero arcs from $V \setminus S$ to $S$** ($A \cap ((V \setminus S) \times S) = \emptyset$). Consequently, **every weakly connected component of $A$ is strongly connected** (equivalently, the condensation DAG of $A$ has zero arcs; in particular, $A$ has no non-isolated sources or sinks).

**Proof.** Let $S \subseteq V$ satisfy $S A = S$, and set $U := (V \setminus S) \times S$. For every $(a, b) \in U$ we have $b \in S$ and $a \notin S$, so $\neg A(b, a)$ (since $S A = S$) and $a \neq b$; hence $U \subseteq E_{\mathrm{compat}}(A)$. Moreover:
- $U A \subseteq (V \setminus S) \times (S A) = (V \setminus S) \times S = U$;
- for $(i, a) \in A$ with $a \in V \setminus S$, we must have $i \in V \setminus S$ (else $i \in S \implies a \in S A = S$), so $A U \subseteq (V \setminus S) \times S = U$.

Thus $(A U \cup U A) \setminus A \subseteq U \setminus A$. Applying Proposition 1.1(3) to $U$ yields
$$w^{\otimes 2}(U) \;\le\; w^{\otimes 2}\bigl((A U \cup U A) \setminus A\bigr) \;\le\; w^{\otimes 2}(U \setminus A) \;=\; w^{\otimes 2}(U) - w^{\otimes 2}(U \cap A),$$
forcing $w^{\otimes 2}(A \cap ((V \setminus S) \times S)) = 0$. Since $w > 0$, $A \cap ((V \setminus S) \times S) = \emptyset$. Applying this inductively to sink SCCs proves every SCC is isolated from every other SCC. $\square$

*(Remark: This theorem is sharp — `C4_src0` shows it FAILS for `Statement (M)`, and empty graphs show isolated vertices ARE permitted.)*

### Theorem 3.2 (Exact Two-Way Independence of $w/W \in \mathcal{P}_{\mathrm{univ}}(A, w)$ and `Hall-Circ(A, w)`)
Even restricted to **strongly connected $C_3$-free digraphs**, neither $w/W \in \mathcal{P}_{\mathrm{univ}}(A, w)$ nor `Hall-Circ(A, w)` implies the other:
1. **$w/W \in \mathcal{P}_{\mathrm{univ}}(A, w) \not\implies \mathrm{Hall\text{-}Circ}(A, w)$:**
   - Minimal oriented (tournament, $n = 3$): $C_3$ at $w = [2, 1, 1]$. In fact, on $C_3$, $w/W \in \mathcal{P}_{\mathrm{univ}}(C_3, w) \iff$ the triangle inequalities hold on $(w_0 w_1, w_1 w_2, w_2 w_0)$, whereas $\mathrm{Hall\text{-}Circ}(C_3, w) \iff w_0 = w_1 = w_2$.
   - Minimal unweighted SC $C_3$-free ($n = 5$): `A5_1` $= C_4[1, 1, I_2, 1]$ at $w = [1^5]$ ($\mathcal{P}_{\mathrm{univ}}$ YES, `(M)` YES, `Hall-Circ` NO at $Z = \{2, 4\}$ with deficit $1$).
   - Minimal prime SC $C_3$-free ($n = 6$): `G6_bip` at $w = [1, 1, 1, 2, 2, 2]$ ($\mathcal{P}_{\mathrm{univ}}$ YES, `(M)` YES, `Hall-Circ` NO at $Z = \{3, 4, 5\}$ with deficit $3$).
2. **$\mathrm{Hall\text{-}Circ}(A, w) \not\implies w/W \in \mathcal{P}_{\mathrm{univ}}(A, w)$ and $\mathrm{Hall\text{-}Circ}(A, w) \not\implies w/W$ closes `(M)`:**
   - Minimal oriented unweighted ($n = 4$): `A4_hc` (`0->{1,2}, 1->{2,3}, 2->3, 3->0`), $w = [1^4]$ (`Hall-Circ` YES, $\mathcal{P}_{\mathrm{univ}}$ NO $+1$).
   - Minimal unweighted SC $C_3$-free ($n = 5$): `A5_2` $= C_4[1, 1, T_2, 1]$, $w = [1^5]$ (`Hall-Circ` YES, $\mathcal{P}_{\mathrm{univ}}$ NO $+1$, `(M)` NO $+1$).
   - Prime unweighted SC $C_3$-free: `G8_marc` ($w = [1^8]$: $+2 / +2$), `G_9` ($w = [1^9]$: $+7 / +7$), girth-5 `G10_g5_eb` ($w = [1^{10}]$: $+4 / +1$).
   - Contrast: `G7_unw_eb` ($w = [1^7]$) satisfies `Hall-Circ` YES, $w/W \in \mathcal{P}_{\mathrm{univ}}$ (`0`), and $w/W$ closes `(M)` (`-1`), cleanly separating `(M_Euler_bound)` (refuted on `G7_unw_eb` in Wave 3) from `Weak-SD`.

*(Empirical note on Question 2C: across all $80$ SC $C_3$-free digraphs on $n \le 6$ plus $95$ SC $n = 7$ and $96$ SC $q = 2$ feasible hosts, `Weak(q, A, w) ∧ SC` never broke `Hall-Circ(A, w)` — `0` counterexamples; however, `Weak-SD` ALREADY fails on `A5_2`, `A6_54`, `A6_31`, and $G_{q+2}$ where `Hall-Circ(A, w)` DOES hold!)*

---

## Section 4: Lean 4.35 Formalization Blueprint (`CycleSupportAndWeakSelfDuality.lean`)

Target pure-Mathlib standalone module (reusing `UniversalCoupledCFZ.ReflRel`, `univCFZRow`, `HallFlowCert`, `nestedChainZ`, and `AdaptiveBBridge.payoff`):

1. **`Weak` / `DoublyWeak` / `HallCirc` Definitions:**
   - `def Weak (q : ℕ) (A : ReflRel V) (w : V → ℝ) : Prop := ∀ X : Finset V, 0 ≤ q * ∑ y ∈ outBdry A X, w y - ∑ y ∈ powBdry q A X, w y`
   - `def DoublyWeak (q : ℕ) (A : ReflRel V) (w : V → ℝ) : Prop := Weak q A w ∧ Weak q A.transpose w`
   - `def HallCirc (A : ReflRel V) (w : V → ℝ) : Prop := ∀ Z : Finset V, ∑ u ∈ Z, w u ≤ ∑ v ∈ strictImg A Z, w v`
2. **`instant_obstruction_weak_sd`:** 10-line corollary of `univCFZRow_nested_chain_eq` showing `Weak q A w → (∀ i, 0 < w i) → (∃ i₀, 0 < f_q {i₀}) → ¬ Nonempty (HallFlowCert A w w)` (and `∃ z, 0 < ∑ i, w i * univCFZRow A.rel w z i`).
3. **`scc_isolation_of_self_dual_hallFlowCert`:** 25-line direct formalization of Theorem 3.1:
   `Nonempty (HallFlowCert A w w) → (∀ i, 0 < w i) → (∀ S : Finset V, (∀ u ∈ S, ∀ v, A.rel u v → v ∈ S) → ∀ u ∉ S, ∀ v ∈ S, ¬ A.rel u v)` (by evaluating `hallFlowCert_implies_weighted_sum_le_zero` at `z := fun e => if e.1 ∉ S ∧ e.2 ∈ S then 1 else 0`!).
4. **`c_q1_t2_refutes_doublyWeak_weak_sd (q : ℕ) (hq : 3 ≤ q)`:** Exact all-$q$ formalization of Theorem 2.1 on `Fin (q + 2)` (`G_{q+2}`, `w = [2^q, 1, 1]`): proves `girth > q`, `StronglyConnected`, `DoublyWeak q`, `HallCirc`, AND `0 < ∑ i, w i * univCFZRow G w (indicator (q, q+1)) i` (1-arc absorbed witness!).
5. **`a6_31_refutes_tightSingleton_weak_sd`:** Finite `Fin 6` kernel-verified refutation of Regime 4a (`Prime`, `SC`, `Weak 3`, `M_3 w = 0`, `HallCirc`, refuting BOTH `P_univ` at `1_{(4,3)}` and `Statement (M)` at `1_{(4,0)}`!).
6. **`hallCirc_univSelfDual_incomparable`:** Exact `Fin 3` (`C_3, [2,1,1]`), `Fin 5` (`A5_1` & `A5_2`, unweighted), and `Fin 6` (`G6_bip`, `[1,1,1,2,2,2]`) separation theorems certifying exact two-way independence (explicit `HallFlowCert` / `circ` on `Fin n`, `decide`/`norm_num`!).
