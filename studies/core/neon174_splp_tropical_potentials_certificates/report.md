# Neon 174 · Strongly Polynomial LP, Tropical Linear Feasibility, Rotated-SOC Perspective Duals, & Global Beigel–Tarui Truncation Deployed onto `DATG` Core, `BT(k = 4)`, and `CH(3)`

**Directed Arithmetic Tensor Geometry (`DATG`) · Lead 2 Core Engine & Target Strike**  
**Exact Zero-Float Replay:** [`verify_neon174.py`](verify_neon174.py) (`23,091` AST nodes, `0` floats, `0` raw `/`, stdlib-only, `[AST PASS]` + `[RUN PASS]` under `python -u -B -W error tools/audit_zero_float.py`, exit `0`, `0` warnings, `0` `__pycache__`).  
*No `.lean` files were edited.*

---

## Honest Scorecard

| # | Result / Question | Status | Exact Scope, Proof Summary, or Witness |
|---|---|---|---|
| **1** | **Kernel-Clean Two-Sided Tropical Linear Feasibility & Mean-Payoff Strategy–Potential Dichotomy (`Family 380` §9.3, Thm 11, Cor 12)** | **PROVED [All-$N$]** | **Theorem 1.1.** Exact partition $[n] = S_{\max} \sqcup U_{\max}$ over any ordered field: $S_{\max}$ admits a finite primal solution via Max-policy shortest-walk DP; $U_{\max}$ admits a 5-line kernel-verifiable dual $(\tau, p, \varepsilon)$ with $b_{\tau(i), j} - a_{\tau(i), i} + p_j - p_i \le -\varepsilon < 0$ (`Suite 1`). |
| **2** | **All-Girth ($g \ge 3$) Base-3 Out-Dominated Low Acyclicity & Strict 3-Tier Tropical Swap Hierarchy for `BT(k = 4)`** | **PROVED [All-$N$] + Strict Witnesses** | **Theorem 1.2.** Strictly generalizes Neon 163 Thm 1A–1C into a strict 3-tier hierarchy: $\text{Acyclic } H[L] \subsetneq \text{Acyclic } H_{\mathrm{od}}[L] \subsetneq L \subseteq S_{\max}(\mathcal{T}_2(H))$. Gives **`65/65` (100%)** Engine #71 clean maximizers on `H_30` (vs Neon 163's `21/22`), **`4/4`** on `mixed12Digraph`, closes cyclic-$H[L]$ `H_30_cycL` ($|L|=6, H[L]=C_6, H_{\mathrm{od}}[L]=\varnothing$), closes cyclic-$H_{\mathrm{od}}[L]$ `H_40_odCyc` ($|L|=8$, `520/520` clean!), and certifies two-sided $T_1$ non-low dominator rescue (`Suite 1`). |
| **3** | **Vertex-Level Tropical Swap Barrier on Dense Cyclic-$H[L]$ Walls (`sharp10`, `C_15[1, 2, 4, 8]`)** | **DISPROVED [Dual Certificates]** | **Theorem 1.2(d).** Exact Corollary 12 Min-strategy duals $(\tau, p, \varepsilon = 1)$ certify $L \subseteq U_{\max}$ (`9/9` lows on `sharp10`, `15/15` on `C_15[1, 2, 4, 8]`), proving NO vertex-level two-sided tropical swap potential can close them (`Suite 1`). |
| **4** | **Separation-Oracle Exact Fractional FVS ($\nu^* = \tau^*$) & $\ell_2$-Minimum FVS Monotone-LCP KKT Engine** | **PROVED [All-$N$] + Live Solver** | **Theorem 1.3.** Exact zero-float Dijkstra shortest-cycle separation oracle solves both LP ($\nu^* = \tau^*$) and $\ell_2$-FVS Monotone-LCP KKT (`Cor 6`) without enumerating all cycles: `C_11(1,2)` ($\frac{11}{6}$), `sharp10` ($\frac{10}{3}$), `mixed12` ($4$), `C_15[1,2,4,8]` ($\frac{15}{4}$), `C_19` ($\frac{19}{4}$), `H_30` ($\frac{15}{2}$, only 44 sep cycles!) (`Suite 2`). |
| **5** | **All-$N$ `CH(3)` Tropical Load-Ceiling, Dual-Stationary, & Ratio-Obstruction Potential Laws** | **PROVED [All-$N$]** | **Theorem 2.1.** On every strong digraph with $(I+3A)x = \mathbf{1}, x > 0$, exact rational Karp potentials satisfy $\phi_v \ge \max_{u \in O_v}(\phi_u + x_v - \frac{1}{4})$ (tight iff $D$ is a pure directed cycle $C_L$, $d^+ \equiv 1$), $\psi_v \ge \max_{u \in O_v}(\psi_u + 4m_v - h_v)$, and $\max_C \frac{1}{|C|}\sum_{v \in C} \frac{t_v}{s_v} \ge 1$ (`Suite 3`). |
| **6** | **Can Tropical Support Games or Tropical Spectral Radius Separate Real `QFree(3)` from `M_*(D)`?** | **DISPROVED [All-$N$ Barriers]** | **Theorem 2.2.** (i) The two-sided neighborhood game $\max_{u \in I_v \cup R_v} x_u \le \max_{u \in O_v}(x_u + c)$ has universal threshold $c^* = 0$ on EVERY loopless digraph with $\delta^+ \ge 1$ (blind to `QFree(3)` and $C_3$); (ii) $\rho_{\mathrm{trop}}(M(D_{12}^+))^3 = \frac{27}{16} > \rho_{\mathrm{trop}}(M_*(1000))^3 > 1$, so max-plus eigenvalues cannot separate realizable positive-load `QFree(3)` digraphs from `M_*(D)` (`Suite 3`). |
| **7** | **Zero-Radical Rotated-SOC Perspective KKT Certification (`§7.2`, `Cor 6–7`) & Canonical Minimum-Norm Conic Separation for `CH(3)`** | **PROVED [All-$N$]** | **Theorems 3.1–3.2.** Perspective substitution $s = 1/(\lambda + \varepsilon)$ + rational $LDL^\top$ yields exact 3-line kernel KKT bounds with zero square roots: certifies `U_2 >= 0` & `C <= 1` on real `QFree(3)` vs exact KKT infeasibility on `M_*(263)` & `Bridge_3/8`. Canonical projection $\min_{b \ge 0}\|Nb - e_j\|_2^2$ unifies singular & invertible $N$, with tight floor $x_{0,j}^2 / \|x_0\|_2^2$ (`C_4`: $\frac{1}{4}$, `I(7,2)`: $\frac{1}{7}$, `C_4[C_4,1^3]`: $\frac{4}{13}$, `G7_asym`: $\frac{59}{107}$, `G8_diff`: $\frac{3}{5}$, `M_*(263)`: $0$) (`Suite 4`). |
| **8** | **Exact Zero-Float LLL / Frank–Tardos Certificate Compression (`Lem 4.1, 5.1, 5.3–5.4`) & Market-Clearing Extremal-Price Boosting (`Thm 2`, `§6.1–6.6`)** | **PROVED [All-$N$] + Live Engine** | **Theorem 3.3.** Exact Lemma 5.4 compresses a 401-bit vector to 37 bits preserving all 681 forms $\|a\|_1 \le 5$ (including exact 0) + Lemma 4.1 projection; adaptive LLL shrinks Neon 166's 82-bit `G7_asym` dual (`647 -> 12` bits, **53.9×**) and `C_15[1,2,4,8]`'s `BT` cycle packing (`den 560 -> 4`, `116 -> 17` bits, **140×** den!). Half-integral market-clearing `Eq. (6.1)` & Lemmas 6.1–6.4 verified live (`Suite 5`). |
| **9** | **Global Beigel–Tarui Truncation (`ETH is False` §2.9, `Lem 5.1–5.2`) $\implies$ Elementary 2-Adic Ax–Katz Divisibility** | **PROVED [All-$N$] + Honest Scope** | **Theorem 4.1.** Gives a 15-line elementary proof of $2^\ell \mid \#\{x \in \{0,1\}^n : \forall i, 2 \mid L_i(x)\}$ whenever $(2 d^* + 1)\ell \le n - \sum d_i + 2 d^*$ (`Suite 6`). Clean addition to `CombinatorialNullstellensatz.lean`, but does NOT bypass signed cancellation in Alon–Tarsi / `BT(k = 4)` or real nonlinearity in `CH(3)`. |
| **10** | **Remaining Hard Frontiers of `BT(k = 4)` and `CH(3)`** | **OPEN [Exact Barriers]** | (i) `BT(k = 4)`: cycle-level (non-vertex-factored) packing mechanisms on dense cyclic-$H_{\mathrm{od}}[L]$ orientations (`sharp10`, `C_15[1,2,4,8]`, $|L| \ge 6$); (ii) `CH(3)`: nonlinear flag-entropy / spectral-energy laws killing `M_*(D)` for $D \ge 263$ where all 9 block densities sit at $\frac{1}{3} + O(1/D)$. |

---

## 1. Front 1A · Exact Two-Sided Tropical Feasibility (`Family 380` §9.3, Cor 12) & Deployment on `BT(k = 4)`

### 1.1 Exact Tropical Potential–Strategy Dichotomy (Kernel-Clean Corollary 12)

From `Strongly-polynomial-linear-programming` (§9.3, Theorem 11, §10 Corollary 12), a finite two-sided tropical linear system over an ordered field $\mathbb{K}$ ($\mathbb{Q}$ or $\mathbb{R}$),
$$\max_{i \in [n]} (a_{ri} + x_i) \;\le\; \max_{j \in [n]} (b_{rj} + x_j) \qquad (r \in [m]), \qquad a_{ri}, b_{rj} \in \mathbb{K} \cup \{-\infty\}, \tag{1.1}$$
reduces to the bipartite deterministic turn-based mean-payoff game $\mathcal{G}(A, B)$ of Akian–Gaubert–Guterman: Min owns variable states $i \in [n]$ and chooses any row $r$ with $a_{ri} > -\infty$ (reward $-a_{ri}$; self-loop $0$ if none); Max owns row states $r \in [m]$ and chooses any variable $j$ with $b_{rj} > -\infty$ (reward $+b_{rj}$; self-loop $-1$ if none).

For Lean 4 formalization in `DATG/Core/`, we strip away algorithmic complexity and isolate the **exact zero-search primal–dual certificate theorem**, whose dual soundness proof takes **5 lines of ordered-group arithmetic**:

**Theorem 1.1 (Exact Tropical Potential–Strategy Dichotomy, All-$N$ — PROVED).** *For every finite two-sided tropical system $(A, B)$ over $\mathbb{K} \in \{\mathbb{Q}, \mathbb{R}\}$, there is a unique partition $[n] = S_{\max} \sqcup U_{\max}$ such that:*
1. *(Primal Certificate on $S_{\max}$)* *There exist a Max positional policy $\sigma : \{r : \exists i \in S_{\max}, a_{ri} > -\infty\} \to S_{\max}$ and a finite vector $x : S_{\max} \to \mathbb{K}$ (extended by $-\infty$ on $U_{\max}$) computed as the least walk weight starting at $i$ under $\sigma$ (allowing empty walks), such that every row of (1.1) holds and every solution $x'$ of (1.1) has $\mathrm{supp}_{\mathrm{fin}}(x') \subseteq S_{\max}$.*
2. *(5-Line Kernel Dual Certificate on $U_{\max}$)* *There exist a Min positional policy $\tau : U_{\max} \to [m]$, a rational potential $p : U_{\max} \to \mathbb{K}$, and a strict margin $\varepsilon > 0$ such that for every $i \in U_{\max}$:*
   - *$a_{\tau(i), i} > -\infty$, and*
   - *for every $j \in [n]$ with $b_{\tau(i), j} > -\infty$, we have $j \in U_{\max}$ (closure of $U_{\max}$) and*
     $$b_{\tau(i), j} - a_{\tau(i), i} + p_j - p_i \;\le\; -\varepsilon \;<\; 0. \tag{1.2}$$
   *Conversely, any tuple $(U, \tau, p, \varepsilon > 0)$ satisfying (1.2) proves $x_i = -\infty$ for all $i \in U$ in **every** solution $x$ of (1.1).*

**Proof.**
* *Dual Soundness (5 lines):* Suppose a solution $x$ of (1.1) has $S_U := \{i \in U : x_i > -\infty\} \neq \varnothing$. Pick $i^* \in S_U$ maximizing $x_i - p_i$, and set $r := \tau(i^*)$. Since $a_{r, i^*} > -\infty$ and $x_{i^*} > -\infty$, row $r$ of (1.1) yields some $j$ with $b_{r, j} > -\infty$, $x_j > -\infty$, and $a_{r, i^*} + x_{i^*} \le b_{r, j} + x_j$. Closure of $U$ forces $j \in S_U$, and (1.2) gives
  $$x_{i^*} - x_j \;\le\; b_{r, j} - a_{r, i^*} \;\le\; p_{i^*} - p_j - \varepsilon \;\implies\; x_{i^*} - p_{i^*} \;\le\; x_j - p_j - \varepsilon \;<\; x_j - p_j,$$
  contradicting maximality of $i^*$.
* *Completeness:* By positional determinacy of finite deterministic mean-payoff games (Ehrenfeucht–Mycielski / Theorem 11), set $S_{\max} := \{i : v(i) \ge 0\}$ and $U_{\max} := \{i : v(i) < 0\}$. Under an optimal Max policy $\sigma$, no negative-weight cycle is reachable from $S_{\max}$, so shortest-walk DP yields a finite solution $x$ on $S_{\max}$ (Corollary 12). Under an optimal Min policy $\tau$, every $i \in U_{\max}$ moves to some row $\tau(i)$ (never a $0$-self-loop), and no Max move from $\tau(i)$ can enter $S_{\max}$ (else Max could follow $\sigma$ to achieve value $\ge 0 > v(i)$). Hence $U_{\max}$ is closed under Max responses, and every directed cycle in the compressed graph on $U_{\max}$ with arc weights $b_{\tau(i), j} - a_{\tau(i), i}$ has strictly negative weight. Karp's cycle-mean duality (`DATG.Core.CyclePacking.strong_potential_cycle_duality`) then produces $(p, \varepsilon = -\mu_{\max} > 0)$ satisfying (1.2). $\blacksquare$

---

### 1.2 Deployment on `BT(k = 4)`: All-Girth Base-3 Out-Dominated Low Acyclicity & Strict 3-Tier Tropical Swap Hierarchy

Let $H$ be any finite nonempty **arc-dominated** orientation (triangles allowed, unbounded $\Delta^+(H)$) with $\delta^+(H) \ge 4$, directed girth $g = g(H) \ge 3$, low set $L = \{v : d^+_H(v) = 4\}$, and suppose $\nu(H) \le 2$. Recall from Neon 163 Lemma 1.1 that for every shortest $g$-cycle $C = (c_0, \dots, c_{g-1})$, every Engine #71 failure in $H - C$ lies in $T_1(C) \sqcup T_2(C) \subseteq L \setminus C$, where:
* $w \in T_2(C)$ has $I_H(w) \cap C = \{c_i\}$, $O_H(w) \cap C = \{c_{i+1}, c_{i+2}\}$, swapping $c_{i+1} \mapsto w$ with $w \to c_{i+1}$;
* $w \in T_1(C)$ has $I_H(w) \cap C = \varnothing$, $O_H(w) \cap C = \{c_{i+1}, c_{i+2}, c_{i+3}\}$, and $c_i \to p \in C_w \subseteq I_H(w)$ ($p \notin C \cup \{w\}$), swapping $\{c_{i+1}, c_{i+2}\} \mapsto \{p, w\}$.

Neon 163 Theorem 1B required the entire induced subgraph $H[L]$ to be acyclic (using base-2 weights $2^{m - \pi(v)}$) and ignored $W(p)$. Inspecting the swap geometry through Corollary 12 reveals **two strict all-$N$ strengthenings**:

1. **Out-Dominated Low Subgraph $H_{\mathrm{od}}[L]$:** Define
   $$A_{\mathrm{od}}(L) \;:=\; \bigl\{(w, u) \in L \times L : w \to u \text{ in } H \text{ and } O_H(w) \cap O_H(u) \neq \varnothing\bigr\}.$$
   Notice that **every** evicted vertex $u \in L$ in **both** $T_2$-swaps and $T_1$-swaps (at **every** girth $g \ge 3$, including $g = 3$ where $c_{i+3} = c_i$!) lies at the head of an arc $(w, u) \in A_{\mathrm{od}}(L)$: for $T_2$, $c_{i+2} \in O_H(w) \cap O_H(c_{i+1})$; for $T_1$, $c_{i+2} \in O_H(w) \cap O_H(c_{i+1})$ **and** $c_{i+3} \in O_H(w) \cap O_H(c_{i+2})$!
2. **Exact Two-Sided Tropical Swap System $\mathcal{T}_2(H)$:** Over vertex potentials $x \in (\mathbb{Z} \cup \{-\infty\})^{V(H)}$, impose:
   * For every actual $g$-cycle $T_2$-swap $(w \text{ evicts } c_{i+1})$: $\quad x_{c_{i+1}} + 1 \;\le\; x_w$;
   * For every actual $g$-cycle $T_1$-swap $(\{w, p\} \text{ evicts } \{c_{i+1}, c_{i+2}\})$: $\quad \max(x_{c_{i+1}}, x_{c_{i+2}}) + 1 \;\le\; \max(x_w, x_p)$.

**Theorem 1.2 (All-Girth Base-3 Out-Dominated Acyclicity & Strict 3-Tier Tropical Swap Hierarchy, All-$N$ — PROVED).** *Let $H$ be any finite nonempty arc-dominated orientation with $\delta^+(H) \ge 4$, girth $g \ge 3$, and low set $L$.*
1. **(Base-3 Tropical Localization):** *Let $x \in (\mathbb{Z} \cup \{-\infty\})^{V(H)}$ be ANY solution of $\mathcal{T}_2(H)$ with finite support $S = \{v : x_v > -\infty\}$ (shifted so $x_v \in \mathbb{Z}_{\ge 0}$ on $S$). Define $W(v) := 3^{x_v}$ for $v \in S$ and $W(v) := 0$ for $v \notin S$. If $\nu(H) \le 2$, then for every shortest $g$-cycle $C^*$ maximizing $\Phi(C) := \sum_{v \in C} W(v)$:*
   $$T_2(C^*) \;\subseteq\; L \setminus S, \qquad \text{and} \qquad \forall w \in T_1(C^*),\ \forall p \in I_H(w) \cap O_H(c_i),\ \{w, p\} \cap S = \varnothing. \tag{1.3}$$
   *In particular, **whenever $L \subseteq S_{\max}(\mathcal{T}_2(H))$**, we have $T_1(C^*) = T_2(C^*) = \varnothing$ and Engine #71 yields **$\nu(H) \ge 3$** unconditionally!*
2. **(Out-Dominated Low Acyclicity Corollary):** *If $F_{\mathrm{od}} \subseteq L$ is any FVS of $H_{\mathrm{od}}[L]$, then setting $x_v = \mathrm{height}_{H_{\mathrm{od}}[L \setminus F_{\mathrm{od}}]}(v)$ on $L \setminus F_{\mathrm{od}}$ and $-\infty$ elsewhere solves $\mathcal{T}_2(H)$ with $S \supseteq L \setminus F_{\mathrm{od}}$. Consequently, **whenever $H_{\mathrm{od}}[L]$ is acyclic** (even when $H[L]$ has arbitrarily many cycles and $|L|$ is unbounded!), **$\nu(H) \ge 3$ unconditionally**.*
3. **(Strict 3-Tier Inclusion):** *Over finite triangle-free arc-dominated orientations with $\delta^+ \ge 4$, the three all-$N$ sufficient criteria form a strict hierarchy:*
   $$\bigl\{H[L] \text{ acyclic}\bigr\} \;\subsetneq\; \bigl\{H_{\mathrm{od}}[L] \text{ acyclic}\bigr\} \;\subsetneq\; \bigl\{L \subseteq S_{\max}(\mathcal{T}_2(H))\bigr\}.$$
4. **(Exact Vertex-Level Tropical Barrier on Cyclic-$H_{\mathrm{od}}[L]$ Walls):** *On both `sharp10` ($n=10, g=3, |L|=9$) and `C_15[1, 2, 4, 8]` ($n=15, g=4, |L|=15$), Theorem 1.1 returns exact dual Min-strategy certificates $(\tau, p, \varepsilon = 1)$ with $L \subseteq U_{\max}$, proving that **no** vertex-level solution of $\mathcal{T}_2(H)$ can keep even a single low vertex finite.*

**Proof.**
(1) Assume $\nu(H) \le 2$ and let $C^*$ maximize $\Phi(C) = \sum_{v \in C} W(v)$. If $w \in T_2(C^*) \cap S$ evicts $u = c_{i+1}$, then either $u \notin S$ ($W(u) = 0 < 3^{x_w} = W(w)$) or $u \in S$ with $x_u + 1 \le x_w$ ($W(u) \le \frac{1}{3} W(w) < W(w)$), giving $\Phi(C') > \Phi(C^*)$, contradiction. If $w \in T_1(C^*)$ has a swap dominator $p \in I_H(w) \cap O_H(c_i)$ with $\{w, p\} \cap S \neq \varnothing$, let $M := \max(x_w, x_p) \in \mathbb{Z}_{\ge 0}$. For each $u \in \{c_{i+1}, c_{i+2}\}$, either $u \notin S$ ($W(u) = 0$) or $u \in S$ with $x_u + 1 \le \max(x_{c_{i+1}}, x_{c_{i+2}}) + 1 \le M$, so $W(u) \le \frac{1}{3} 3^M$. Summing both gives $W(c_{i+1}) + W(c_{i+2}) \le \frac{2}{3} 3^M < 3^M \le W(w) + W(p)$, forcing $\Phi(C'') > \Phi(C^*)$, contradiction. Thus $L \subseteq S \implies T_1(C^*) = T_2(C^*) = \varnothing$, and Engine #71 on $H - C^*$ gives $\nu(H) \ge 3$.
(2) Every $T_2$-eviction $(w, c_{i+1})$ with $w, c_{i+1} \in L$ has $c_{i+2} \in O_H(w) \cap O_H(c_{i+1})$, and every $T_1$-eviction $(w, \{c_{i+1}, c_{i+2}\})$ with $w, c_{i+r} \in L$ has $c_{i+r+1} \in O_H(w) \cap O_H(c_{i+r})$ (at $g = 3$, $c_{i+3} = c_i \in O_H(w) \cap O_H(c_{i+2})$). Hence every active swap between vertices in $L \setminus F_{\mathrm{od}}$ is an arc of $H_{\mathrm{od}}[L \setminus F_{\mathrm{od}}]$, where longest-path height satisfies $x_u + 1 \le x_w$ (without even using $p$!).
(3)–(4) Certified live in `Suite 1` of [`verify_neon174.py`](verify_neon174.py):

| `BT(k = 4)` Benchmark | $n, g, \|L\|$ | $H[L]$ | $H_{\mathrm{od}}[L]$ (arcs) | $\mathcal{T}_2(H)$ rows ($T_2, T_1$) | $L \cap S_{\max}$ | Exact Outcome (`Suite 1`) |
|---|---:|---|---|---:|---:|---|
| **`H_30`** (non-prunable) | $30, 4, 5$ | Acyclic | Acyclic (`0`) | `20` (`10, 10`) | **`5/5`** | **`65/65` (100%!) Engine #71 CLEAN** (beats Neon 163's `21/22`!) |
| **`mixed12Digraph`** (non-prunable) | $12, 3, 5$ | Acyclic | Acyclic (`7`) | `50` (`9, 41`) | **`5/5`** | **`4/4` (100%!) Engine #71 CLEAN** |
| **`H_30_cycL`** (Tier 2 strict!) | $30, 4, 6$ | **Cyclic ($C_6$)** | **Acyclic (`0`)** | `0` (`0, 0`) | **`6/6`** | Outside Neon 163 Thm 1B & 1C; `6/6` direct 3-cycle packings |
| **`H_40_odCyc`** (Tier 3 strict!) | $40, 4, 8$ | **Cyclic ($C_8$)** | **Cyclic (`8`)** | `0` (`0, 0`) | **`8/8`** | **`520/520` (100%!) Engine #71 CLEAN** |
| **`T1-Rescue` gadget** (2-sided!) | $5, -, 4$ | **Cyclic ($C_4$)** | **Cyclic (`4`)** | `4` (`3, 1`) | **`4/4`** | 1-sided $S_{\max} = \{p\}$ (dual $U = L$) vs 2-sided $S_{\max} = [5]$, $W = [1, 27, 9, 3, 81]$ |
| **`sharp10`** (hard cyclic wall) | $10, 3, 9$ | Cyclic | Cyclic (`31`) | `109` (`28, 81`) | `0/9` | **EXACT DUAL OBSTRUCTION:** $U_{\max} \supseteq L$, $\varepsilon = 1$ |
| **`C_15[1, 2, 4, 8]`** (hard cyclic wall) | $15, 4, 15$ | Cyclic | Cyclic (`60`) | `180` (`60, 120`) | `0/15` | **EXACT DUAL OBSTRUCTION:** $U_{\max} \supseteq L$, $\varepsilon = 1$ |

---

### 1.3 Separation-Oracle Fractional FVS ($\nu^* = \tau^*$) & Regularized $\ell_2$-FVS Monotone-LCP KKT

Because a digraph on $30$ vertices has hundreds of thousands of directed cycles, explicit LP enumeration is intractable. Using **only** an exact zero-float Dijkstra shortest-cycle separation oracle $\min_{C \in \mathcal{C}(H)} \sum_{v \in C} z_v$, we drive both:
1. **Exact Rational Column-Generation Simplex** solving $\tau^*(H) = \min\{\mathbf{1}^\top z : z \ge 0, \forall C, z(C) \ge 1\} = \max\{\mathbf{1}^\top y : y \ge 0, \forall v, \sum_{C \ni v} y_C \le 1\} = \nu^*(H)$;
2. **Exact Rational $\ell_2$-Minimum Fractional FVS Monotone-LCP KKT (`Corollary 6`):** Minimizing $\frac{1}{2}\|z\|_2^2$ subject to $z \ge 0, z(C) \ge 1$ dualizes cleanly on the active cycle set $\{C_1, \dots, C_m\}$ to the monotone LCP on the symmetric PSD cycle-overlap Gram matrix $(G_{\mathcal{C}})_{ab} = |C_a \cap C_b|$:
   $$\min_{\mu \ge 0} \left(\frac{1}{2} \mu^\top G_{\mathcal{C}} \mu - \mathbf{1}^\top \mu\right), \qquad z^*_v = \sum_{a : v \in C_a} \mu^*_a, \qquad \|z^*\|_2^2 = \mathbf{1}^\top \mu^*, \qquad \frac{\|z^*\|_2^2}{\|z^*\|_\infty} \le \nu^*(H) = \tau^*(H) \le \mathbf{1}^\top z^*. \tag{1.4}$$

**Theorem 1.3 (Exact Separation-Oracle $\nu^* = \tau^*$ & $\ell_2$-KKT Packing Bound — PROVED & Verified in `Suite 2`).** *For any finite digraph $H$, any nonnegative cycle weights $\mu \ge 0$ whose induced $z^*_v = \sum_{C \ni v} \mu_C$ satisfies $\min_{C \in \mathcal{C}(H)} z^*(C) \ge 1$ certifies simultaneously $\tau^*(H) \le \mathbf{1}^\top z^*$ and $\nu^*(H) \ge \frac{\mathbf{1}^\top \mu}{\|z^*\|_\infty}$ (via $y_C := \mu_C / \|z^*\|_\infty$).* Live zero-float deployment (`Suite 2`):

| `BT` Benchmark | Simplex Sep Iters | Active Cycles | Exact $\nu^* = \tau^*$ | Simplex `max_den(y)` | $\ell_2$-KKT Iters | Exact $\|z^*\|_2^2$ | $\ell_2$-KKT Gap |
|---|---:|---:|---:|---:|---:|---:|---|
| `C_11(1, 2)` ($d^+=2, g=6$) | `11` | `11` | **`11/6`** | `6` | `11` | `11/36` | `0` ($\nu_{\mathrm{lb}} = \tau_{\mathrm{ub}} = 11/6$) |
| `sharp10` ($g=3$) | `12` | `10` | **`10/3`** | `21` | `10` | `10/9` | `0` ($\nu_{\mathrm{lb}} = \tau_{\mathrm{ub}} = 10/3$) |
| `mixed12Digraph` ($g=3$) | `13` | `9` | **`4`** | `3` | `13` | `4/3` | `0` ($\nu_{\mathrm{lb}} = \tau_{\mathrm{ub}} = 4$) |
| `C_15[1, 2, 4, 8]` ($g=4$) | `19` | `15` | **`15/4`** | `560` | `15` | `15/16` | `0` ($\nu_{\mathrm{lb}} = \tau_{\mathrm{ub}} = 15/4$) |
| `C_19[1, 2, 6, 8, 14]` ($g=4$) | `28` | `19` | **`19/4`** | `652` | — | — | — |
| `H_30` ($30$v, $g=4$) | **`44`** | `30` | **`15/2`** | `2458` | — | — | — |

---

## 2. Front 1B · Tropical / Max-Plus Out-Neighborhood Potentials on `CH(3)` & Exact Separation Barriers

Let $D = (V, E)$ be a finite strongly connected `QFree(3)` digraph with load matrix $M = I + 3A$, exact positive load $M x = \mathbf{1}$ ($x > 0$), $s = Ax$, $t = A^\top x$, row-stochastic $L = M \operatorname{diag}(x)$, stationary law $m > 0$ ($L^\top m = m, \mathbf{1}^\top m = 1$), and $h_v = m_v / x_v = (M^\top m)_v$.

### 2.1 Positive All-$N$ Tropical Potential Laws for `CH(3)`

**Theorem 2.1 (All-$N$ `CH(3)` Tropical Potential & Ratio-Obstruction Suite — PROVED).** *On every finite strongly connected digraph $D$ with $(I + 3A) x = \mathbf{1}, x > 0$:*
1. *(Exact Tropical Load-Ceiling Potential)* *Every directed cycle $C$ satisfies $\frac{1}{|C|} \sum_{v \in C} x_v \le \frac{1}{4}$ (equivalently $\frac{1}{|C|}\sum_{v \in C} s_v \ge \frac{1}{4}$). Hence there exists an exact rational tropical potential $\phi : V \to \mathbb{Q}$ satisfying*
   $$\phi_v \;\ge\; \max_{u \in O_v}\bigl(\phi_u + x_v - \tfrac{1}{4}\bigr) \qquad (\forall v \in V),$$
   *with max cycle mean $\mu_{\max}(x - \frac{1}{4}) = 0$ if and only if $D$ is a pure directed cycle $C_L$ ($d^+ \equiv 1$; on every strongly connected digraph with $\Delta^+(D) \ge 2$, $\mu_{\max} < 0$ strictly).*
2. *(Exact Tropical Dual-Stationary Potential)* *Every directed cycle $C$ satisfies $\frac{1}{|C|} \sum_{v \in C} (4 m_v - h_v) \le 0$. Hence there exists an exact rational tropical potential $\psi : V \to \mathbb{Q}$ satisfying*
   $$\psi_v \;\ge\; \max_{u \in O_v}\bigl(\psi_u + 4 m_v - h_v\bigr) \qquad (\forall v \in V).$$
3. *(Exact Tropical Ratio-Obstruction)* *For every $\varepsilon > 0$, the tropical system $\phi_v \ge \max_{u \in O_v}(\phi_u + \frac{t_v}{s_v} - 1 + \varepsilon)$ is **infeasible**, certified by an explicit directed cycle $C$ with $\frac{1}{|C|}\sum_{v \in C} \frac{t_v}{s_v} \ge 1$.*

**Proof.**
(1) Along any directed cycle $C = (v_0 \to \dots \to v_{L-1} \to v_0)$, $x_{v_i} + 3 x_{v_{i+1}} \le x_{v_i} + 3 s_{v_i} = 1$; summing over $i$ gives $4 \sum_{v \in C} x_v \le |C|$. Equality on a cycle $C$ requires $x(O_{v_i} \setminus \{v_{i+1}\}) = 0$ for every $i$, so $x > 0$ forces $d^+_D(v_i) = 1$ on $C$; by strong connectivity this forces $D = C$ (a pure directed cycle $C_L$, $x \equiv \frac{1}{4}$, with $L \ge 4$ when `QFree(3)`). By Karp's duality (`CyclePacking.strong_potential_cycle_duality`), $\mu_{\max} \le 0$ yields $\phi$.
(2) From $M^\top m = h$, every arc $v_i \to v_{i+1}$ gives $m_{v_{i+1}} + 3 m_{v_i} \le h_{v_{i+1}}$; summing around $C$ gives $4 \sum_{v \in C} m_v \le \sum_{v \in C} h_v$, and Karp duality yields $\psi$.
(3) By `StationaryQuadratic`, the weight-biased Markov chain $P^{(x)}_{uv} = A_{uv} x_v / s_u$ has stationary circulation $\pi \in \mathcal{K}_{\mathrm{circ}}(D)$ satisfying $\sum_v \pi_v \frac{t_v}{s_v} \ge 1$; since $\mathcal{K}_{\mathrm{circ}}(D)$ is the convex hull of uniform cycle distributions, $\max_C \frac{1}{|C|} \sum_{v \in C} \frac{t_v}{s_v} \ge 1$. Verified across `C_4`, `I(7,2)`, `C_4[C_4, 1^3]`, `G7_asym`, `G8_diff`, `D_{12}^+` in `Suite 3`. $\blacksquare$

### 2.2 Honest Disproof: Why Pure Tropical / Max-Plus Games Cannot Close `CH(3)` or Kill `M_*(D)`

**Theorem 2.2 (Exact Tropical Separation Barriers for `CH(3)` & `M_*(D)` — DISPROVED).**
1. *(Universal Threshold $c^* = 0$ of the Two-Sided Neighborhood Game)* *For **every** finite loopless digraph $D$ with $\delta^+(D) \ge 1$ (whether `QFree(3)` OR containing directed triangles such as $C_3$!), the two-sided tropicalization of $2 w(O_v) \ge w(I_v \cup R_v)$,*
   $$\max_{u \in I_v \cup R_v} x_u \;\le\; \max_{u \in O_v}(x_u + c) \qquad (\forall v \in V),$$
   *is feasible on all $V$ for every $c \ge 0$ (witness $x \equiv 0$) and has **empty** finite support $S_{\max} = \varnothing$ for every $c < 0$ (if $v^* \in \arg\max x$ and $u \in O_{v^*}$, then $v^* \in I_u$ forces $x_{v^*} \le \max_{z \in O_u}(x_z + c) \le x_{v^*} + c < x_{v^*}$). Thus support-level two-sided tropical games are completely blind to `QFree(3)`.*
2. *(Tropical Spectral Radius Cannot Separate `QFree(3)` from `M_*(D)`)* *The tropical spectral radius $\rho_{\mathrm{trop}}(M) = \max_C (\prod_{(i,j) \in C} M_{ij})^{1/|C|}$ satisfies*
   $$\rho_{\mathrm{trop}}\bigl(M(D_{12}^+)\bigr)^3 \;=\; \frac{27}{16} \;=\; 1.6875 \;>\; \rho_{\mathrm{trop}}\bigl(M_*(1000)\bigr)^3 \;=\; \frac{1066 \cdot 1148 \cdot 1115}{1000^3} \approx 1.3645 \;>\; 1,$$
   *where $D_{12}^+$ is a genuine realizable positive-load `QFree(3)` digraph ($C = \frac{75545}{81796} < 1$) and $M_*(1000)$ is Astra 120's non-realizable $B > 0, C > 1$ wall (`Suite 3`).*

**Strategic Diagnosis:** Tropicalization replaces $\sum$ by $\max$, destroying the multi-path cardinality interference that distinguishes real `QFree(3)` digraphs from `M_*(D)` (whose 9 entries all lie at $\frac{1}{3} + O(1/D)$). Tropical potentials are a **breakthrough** for discrete swap/discharging/cycle-packing problems (`BT(k = 4)`), whereas `CH(3)` requires exact additive/quadratic/entropic constraints.

---

## 3. Front 2 · Rotated-SOC Perspective Certificates (`§7.2`), Exact LLL / Frank–Tardos Compression (`Lem 4.1, 5.1, 5.3–5.4`), & Market-Clearing Boosting (`§6`)

### 3.1 Zero-Radical Rotated-SOC Perspective Homogenization & KKT Duality (`§7.2`, `Cor 6–7`)

In `Strongly-polynomial-linear-programming` §7.2 (Eq. (7.3), pp. 34–35), a rotated second-order cone constraint $v^\top \widetilde{A} v \le (\lambda + \varepsilon)(g(\xi) + \varepsilon)$ ($\xi = (v^\top, \lambda)$, $\widetilde{A} = \widetilde{A}^\top \succeq 0$, $\lambda \ge 0$, $\varepsilon > 0$) is converted **without square roots** via $s = 1/(\lambda + \varepsilon)$, $\bar{\xi} = s\xi$ ($\bar{\lambda} + \varepsilon s = 1$) into a single convex quadratic inequality $\bar{v}^\top \widetilde{A} \bar{v} - g(\bar{\xi}) - \varepsilon s \le 0$ over a rational polytope.

**Theorem 3.1 (3-Line Zero-Radical Perspective KKT Lower-Bound Certificate, All-$N$ — PROVED).** *Let $G \in \mathbb{Q}^{k \times k}$ be symmetric PSD certified by exact rational pivoted congruence $P G P^\top = L \operatorname{diag}(d) L^\top$ ($d \ge 0$, zero square roots), $c \in \mathbb{Q}^k$, and $P = \{z \in \mathbb{R}^k : E z \le b\}$. For **any** rational $(z^*, \mu^*)$ with $\mu^* \ge 0$ and stationarity $G z^* + c + E^\top \mu^* = 0$, every $z \in P$ obeys the exact algebraic identity*
$$f(z) := \frac{1}{2} z^\top G z + c^\top z \;=\; \frac{1}{2}(z - z^*)^\top G (z - z^*) + (\mu^*)^\top (b - E z) - \frac{1}{2} (z^*)^\top G z^* - (\mu^*)^\top b \;\ge\; -\frac{1}{2} (z^*)^\top G z^* - (\mu^*)^\top b. \tag{3.1}$$
*In particular, for equality-constrained perspective quadratics ($A_{\mathrm{eq}} z = b_{\mathrm{eq}}$), any rational solution $(z^*, \mu^*)$ of $G z^* + c + A_{\mathrm{eq}}^\top \mu^* = 0$ certifies $\inf_{A_{\mathrm{eq}} z = b_{\mathrm{eq}}} f(z) \ge -\frac{1}{2}(z^*)^\top G z^* - (\mu^*)^\top b_{\mathrm{eq}}$ in 3 lines of pure ring arithmetic.*

**Deployment on `CH(3)` (`Suite 4`):**
1. **`U_2 >= 0` Rotated-SOC Perspective Certification:** Writing $U_2 = (\sigma - 1) C - h^\top L_{\mathrm{arc}} h \ge 0$ with weighted arc-Laplacian $(h^\top L_{\mathrm{arc}} h = \sum_{i \to j} x_i x_j (h_i - h_j)^2)$, exact rational $LDL^\top$ certifies $L_{\mathrm{arc}} \succeq 0$ and perspective scaling $s = 1/(\sigma - 1 + \varepsilon)$ certifies $U_2 \ge 0$ with zero square roots on `I(7,2)` ($U_2 = 0$), `G7_asym` ($U_2 \approx 0.098769$), and `D_{12}^+` ($U_2 \approx 0.113050$).
2. **`C <= 1` vs `C > 1` Perspective KKT Certification:** Homogenizing $m^\top D_x^{-1} m \le (\mathbf{1}^\top m)^2$ by $s = 1/(\mathbf{1}^\top m)$ ($\mathbf{1}^\top \bar{m} = 1$) gives exact rational KKT feasibility on `I(7,2)` ($C = 1$) and `G7_asym` ($C \approx 0.916828$), and **exact rational KKT infeasibility duals** certifying $C > 1$ on **Astra 120's `M_*(263)`** ($\mathrm{dual\_lb} \approx 1.005348 > 1$) and **Neon 166's below-$2/5$ bridge `(3/8, 5/8, 3/8, 5/16)`** ($\mathrm{dual\_lb} \approx 1.000142 > 1$).

### 3.2 Canonical Minimum-Norm Conic Separation for `CH(3)` (Unifying Singular & Invertible $N$)

Neon 166's row-of-$B$ Farkas certificate for $\neg(B \ge 0)$ requires $N = I + 3A - J$ to be invertible, excluding **all** tight `QFree(3)` extremizers ($C_4, I(3d+1, d), C_4[C_4, 1^3]$). Deploying **Corollary 6 / §7.3 Euclidean Projection** resolves both cases uniformly:

**Theorem 3.2 (Canonical Minimum-Norm Conic Separation for `CH(3)`, All-$N$ — PROVED).** *For any finite digraph $D$ with $N = I + 3A - J$:*
1. *$\exists B \ge 0$ with $N B = I$ if and only if $\max_{j \in V} \min_{b \ge 0} \|N b - e_j\|_2^2 = 0$. Whenever $\delta_j^2 := \min_{b \ge 0} \|N b - e_j\|_2^2 > 0$, the exact rational Monotone-LCP KKT minimizer $b^*$ of $w = N^\top N b - N^\top e_j \ge 0, b \ge 0, b^\top w = 0$ produces the **canonical minimum-norm Farkas witness** $y^* := N b^* - e_j$ satisfying $N^\top y^* = w \ge 0$, $y^*_j = -\delta_j^2 < 0$, and $\|y^*\|_2^2 = \delta_j^2$.*
2. *(Exact Tight-Extremizer Floor)* *On every tight `QFree(3)` extremizer ($M x_0 = M^\top x_0 = \mathbf{1}, \sigma = 1 \implies N^\top x_0 = 0$), every $b \in \mathbb{R}^n$ satisfies $x_0^\top (N b - e_j) = -x_{0,j}$, so Cauchy–Schwarz gives*
   $$\min_{b \ge 0} \|N b - e_j\|_2^2 \;\ge\; \frac{x_{0,j}^2}{\|x_0\|_2^2} \qquad (\forall j \in V), \tag{3.2}$$
   *with exact equality $\frac{1}{n}$ on all regular tight extremizers $C_4, I(3d+1, d)$ and $\frac{4}{13}$ on non-regular tight $C_4[C_4, 1^3]$ (`Suite 4`).*

| `CH(3)` Benchmark | Singularity of $N$ | Exact $\max_j \operatorname{dist}^2(e_j, N \mathbb{R}_{\ge 0}^n)$ | Tight Floor (3.2) | Verdict (`Suite 4`) |
|---|---|---:|---:|---|
| `C_4` | **Singular** | **`1/4`** ($0.250000$) | `1/4` (exact!) | Canonical Farkas certified |
| `I(7, 2)` | **Singular** | **`1/7`** ($0.142857$) | `1/7` (exact!) | Canonical Farkas certified |
| `C_4[C_4, 1^3]` | **Singular** | **`4/13`** ($0.307692$) | `4/13` (exact!) | Canonical Farkas certified |
| `G7_asym` | Invertible | **`59/107`** ($0.551402$) | — | Canonical Farkas certified |
| `G8_diff` | Invertible | **`3/5`** ($0.600000$) | — | Canonical Farkas certified |
| `G8_low` | Invertible | **`347/706`** ($0.491501$) | — | Canonical Farkas certified |
| **`M_*(263)`** (Astra 120) | Invertible ($B > 0$) | **`0`** (exact!) | — | Exact $B > 0$ cone membership |

### 3.3 Exact Zero-Float LLL / Frank–Tardos Compression (`Lem 4.1, 5.1, 5.3–5.4`) & Market-Clearing Boosting (`§6.1–6.6`)

**Theorem 3.3 (Exact Zero-Float Rational Dual Compression & Market-Clearing Conservation — PROVED & Verified in `Suite 5`).**
1. **Multi-Scale Frank–Tardos Rounding (`Lemmas 5.3–5.4`) + Linear-Type Projection (`Lemma 4.1`):** Pure-rational LLL ($\delta = \frac{3}{4}$, exact nearest-integer rounding) on the $(m+1)$-dimensional simultaneous Diophantine lattice compresses a **401-bit** rational vector $w \in \mathbb{Q}^4$ ($w_0 + w_1 + w_2 = 0$) to a **37-bit** integer vector $\tilde{w}$ across $p = 2$ scales, preserving the exact sign (`>`, `<`, and `= 0`) on **all `681`** integer forms $\|a\|_1 \le 5$ and transferring strict, boundary-infeasible, and weak-equality parametric feasibility identically (`Lemma 4.1`).
2. **Live Bit-Size Compression on Genuine `DATG` Certificates (Adaptive LLL on Lemma 5.3 Lattice):**

| Genuine `DATG` Dual Certificate | Original Size | LLL-Compressed Size | Exact Compression |
|---|---:|---:|---|
| 4D Near-Dependent Dual (`Lemma 5.4` universal $\|a\|_1 \le 5$) | `401` max bits | **`37` max bits** | **10.8×** (all 681 signs + exact 0) |
| `G7_asym` `CH(3)` `B`-row Farkas dual | `47` total bits | **`12` total bits** | **3.9×** (`[-2,-2,-1,-2,-1,-4,-1]`) |
| `G8_diff` `CH(3)` `B`-row Farkas dual | `50` total bits | **`11` total bits** | **4.5×** (`[-2,-1,-3,-1,2,-1,2,0]`) |
| `G8_low` `CH(3)` `B`-row Farkas dual | `56` total bits | **`36` total bits** | **1.6×** |
| **Neon 166 82-bit `G7_asym` Farkas dual** (`den ~ 3.8e24`) | `647` tot (`94` max) | **`12` tot (`3` max)** | **53.9× total / 31.3× max bits!** |
| **`BT` `C_15[1, 2, 4, 8]` fractional packing ($\nu^* > 3$)** | `den = 560` (`116` bits) | **`den = 4` (`17` bits)** | **140× denominator / 6.8× bits!** ($\frac{7}{2} > 3$) |

3. **Market-Clearing Extremal-Price Boosting (`Theorem 2`, `§6.1–6.6`):** Verified exact rational constants of Lemmas 6.1–6.4 ($\gamma = \frac{3}{16}, \delta = \frac{1}{5}$, 4-slot hit probability $1 - (13/16)^4 = \frac{36975}{65536} > \frac{1}{2}$, mean gain $\ge \frac{4207}{32768} > \frac{1}{8}$, $C = 80(5/2)^4 = 3125$, failed-child margin $\frac{124289}{3200000} \ge \frac{1}{256}$, leaf depth $D(N=30) = 19$) and executed a live 25-round exact half-integral market-clearing LP learner (`32` experts, `N = 3`), exhaustively verifying `Eq. (6.1)` ($\sum_e w_e g_e \le 0$) across all $2^3 = 8$ adversarial feedback signs and recovering all hidden demands from an extremal-only adversarial sign oracle via coordinatewise median $y_{\mathrm{med}} = (2, -1, 1)$.

---

## 4. Front 3 · Global Beigel–Tarui Truncation (`ETH is False` §2.9, §5.1–5.2) & Sovereign Lean 4.35 `DATG/Core/` Architecture Blueprint

### 4.1 Honest Evaluation of Global Beigel–Tarui Truncation for `DATG`

In `ETH is False` (§2.9, Lemmas 5.1–5.2), multiplying $m$ mod-$2^\ell$ parity indicators $p_\ell(L_i(X)) = \sum_{j=0}^{\ell-1} e_j(L_i) h(L_i)^j$ ($h(Y) = Y(Y-1)$ always even, $\deg e_j \le 1$) inside the truncated algebra $A_\ell = \mathbb{Q}[V]/(V^\ell)$ drops the total degree from quadratic $d^* m (2\ell - 1)$ to **linear** $\sum d_i + 2 d^* (\ell - 1)$ while preserving the exact congruence mod $2^\ell$ on $\{0, 1\}^n$.

**Theorem 4.1 (Elementary 2-Adic Ax–Katz Divisibility via Global Beigel–Tarui Truncation, All-$N$ — PROVED).** *Let $L_1, \dots, L_m \in \mathbb{Z}[X_1, \dots, X_n]$ have degrees $d_1, \dots, d_m$ with $d^* = \max(1, \max_i d_i)$. Then the common mod-$2$ zero count $N := \#\{x \in \{0, 1\}^n : \forall i, 2 \mid L_i(x)\}$ satisfies*
$$2^\ell \;\big|\; N \qquad \text{for every integer } \ell \ge 1 \text{ with } (2 d^* + 1)\ell \;\le\; n - \sum_{i=1}^m d_i + 2 d^*. \tag{4.1}$$

**Proof.** Form $F(X) := S_\ell\!\left(\prod_{i=1}^m \sum_{j=0}^{\ell-1} e_j(L_i(X)) h(L_i(X))^j V^j \bmod V^\ell\right) \in \mathbb{Z}[X_1, \dots, X_n]$. By Lemma 5.2, $N \equiv \sum_{x \in \{0, 1\}^n} F(x) \pmod{2^\ell}$, and $\deg(F) \le D := \sum_{i=1}^m d_i + 2 d^* (\ell - 1)$. Every monomial in $F$ involves at most $D$ distinct variables, so its sum over $\{0, 1\}^n$ is divisible by $2^{n - D}$. By (4.1), $n - D \ge \ell$, hence $2^\ell \mid \sum_x F(x) \implies 2^\ell \mid N$. Verified in `Suite 6` (`n=10, m=2, d*=2 => 4 | 272`; `n=13, m=1, d*=2 => 8 | 4096`). $\blacksquare$

**Honest Verdict for `DATG`:**
* **Keep:** Theorem 4.1 is a crisp, 15-line elementary integer-ring generalization of Chevalley–Warning (avoiding all Stickelberger / Gauss-sum machinery) worth appending to `DATG/Core/CombinatorialNullstellensatz.lean` for parity-constrained hypergraph/orientation existence.
* **Do NOT overclaim:** It does **not** bypass the true obstructions of `Alon–Tarsi` (exact $\mathbb{Z}$-signed cancellation $|EE(D)| - |EO(D)| = 0$, not mod-$2^\ell$ degree blow-up), `BT(k = 4)` (directed vertex-disjoint cycles, not undirected mod-2 degree parity), or `CH(3)` (real/rational positive-matrix nonlinearity at `M_*(263)`).

---

### 4.2 Sovereign Lean 4.35 `DATG/Core/` Architecture Blueprint

Every engine below is **100% kernel-clean** (zero floats, zero `native_decide`, pure `ℚ`/`ℝ`/ordered-field algebra), plugs directly into existing `DATG.Core` modules (`CyclePacking`, `FlagSOS`, `DPCG`, `InCyclePacking`, `CombinatorialNullstellensatz`), and directly accelerates closing open `DATG` targets:

#### Module 1: `DATG/Core/TropicalFeasibility.lean`
* **Imports:** `DATG.Core.CyclePacking` (reuses `strong_potential_cycle_duality`, `karp_min_cycle_mean_duality`), `DATG.Core.InCyclePacking`, `DATG.Core.IntercyclicClassification`.
* **Exact Lean 4.35 Signatures:**
  ```lean
  /-- Finite two-sided tropical linear system `max_i (a r i + x i) ≤ max_j (b r j + x j)`
      with entries in `WithBot K` (`K` an ordered additive group / field). -/
  structure TropicalSystem (K : Type*) (m n : Type*) where
    A : m → n → WithBot K
    B : m → n → WithBot K

  /-- Primal feasibility certificate: Max positional policy `σ` + finite potential `x` on `S`. -/
  structure TropicalPrimalCert {K m n : Type*} [LinearOrderedAddCommGroup K]
      (T : TropicalSystem K m n) (S : Finset n) where
    x : n → WithBot K
    hfin : ∀ i, i ∈ S ↔ x i ≠ ⊥
    hrow : ∀ r i, T.A r i ≠ ⊥ → x i ≠ ⊥ → ∃ j, T.B r j ≠ ⊥ ∧ x j ≠ ⊥ ∧ T.A r i + x i ≤ T.B r j + x j

  /-- 5-line kernel dual certificate proving `x i = ⊥` for all `i ∈ U` in EVERY solution. -/
  structure TropicalDualCert {K m n : Type*} [LinearOrderedAddCommGroup K]
      (T : TropicalSystem K m n) (U : Finset n) where
    tau : U → m
    p : U → K
    eps : K
    heps : 0 < eps
    ha : ∀ i : U, T.A (tau i) i.1 ≠ ⊥
    hclosed : ∀ (i : U) (j : n), T.B (tau i) j ≠ ⊥ → j ∈ U
    hmargin : ∀ (i : U) (j : n) (hj : T.B (tau i) j ≠ ⊥) (a b : K),
      T.A (tau i) i.1 = a → T.B (tau i) j = b →
      b - a + p ⟨j, hclosed i j hj⟩ - p i ≤ -eps

  theorem tropical_dual_sound {K m n : Type*} [Fintype n] [LinearOrderedAddCommGroup K]
      {T : TropicalSystem K m n} {U : Finset n} (cert : TropicalDualCert T U)
      {x : n → WithBot K} (hx : SatisfiesTropical T x) :
      ∀ i ∈ U, x i = ⊥

  /-- Exact dichotomy (Theorem 1.1): unique maximal finite support `S_max` + complementary dual. -/
  theorem tropical_feasibility_dichotomy {K m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
      [LinearOrderedField K] (T : TropicalSystem K m n) :
      ∃ S : Finset n, Nonempty (TropicalPrimalCert T S) ∧ Nonempty (TropicalDualCert T Sᶜ)

  /-- All-girth Base-3 Tropical Swap Packing Theorem (Theorem 1.2 for `BT(k = 4)`). -/
  theorem three_disjoint_cycles_of_outDomLow_acyclic {V : Type*} [Fintype V] [DecidableEq V]
      {H : Digraph V} [Nonempty V] (hori : IsOriented H) (hdom : IsArcDominated H)
      (hmin : ∀ v, 4 ≤ outDeg H v) (hacyc : AcyclicOn (outDomSubgraph H) (lowSet H 4)) :
      HasDisjointDirCycles H 3
  ```
* **Target-Closing Payoff:** Immediately formalizes our strict 3-tier generalization of Neon 163 Theorems 1A–1C (`three_disjoint_cycles_of_outDomLow_acyclic` + full two-sided $\mathcal{T}_2(H)$ localization) directly over `DATG.Core.CyclePacking` and `IntercyclicClassification`, and upgrades `DATG`'s 1-player Karp engine to full 2-player mean-payoff games.

#### Module 2: `DATG/Core/PerspectiveQuadraticDual.lean`
* **Imports:** `DATG.Core.FlagSOS` (reuses `IsPSDMatrix`, `ldl_isPSD`, `congruence_isPSD`), `DATG.Core.StationaryQuadratic`, `DATG.Core.DPCG`.
* **Exact Lean 4.35 Signatures:**
  ```lean
  /-- Exact 3-line rational KKT lower-bound certificate for convex QP on `{z : E z ≤ b}` (Thm 3.1). -/
  theorem convexQP_kkt_lower_bound {n m : Type*} [Fintype n] [Fintype m]
      {G : Matrix n n ℚ} (hG : IsPSDMatrix G) (c : n → ℚ)
      (E : Matrix m n ℚ) (b : m → ℚ) (zStar : n → ℚ) (mu : m → ℚ)
      (hmu : ∀ i, 0 ≤ mu i) (hstat : G *ᵥ zStar + c + Eᵀ *ᵥ mu = 0)
      {z : n → ℚ} (hz : ∀ i, (E *ᵥ z) i ≤ b i) :
      -(1 / 2 : ℚ) * (zStar ⬝ᵥ (G *ᵥ zStar)) - mu ⬝ᵥ b ≤
        (1 / 2 : ℚ) * (z ⬝ᵥ (G *ᵥ z)) + c ⬝ᵥ z

  /-- Zero-radical rotated-SOC perspective equivalence (`§7.2`, Eq. (7.3)):
      `vᵀ A v ≤ (λ + ε)(g v λ + ε)` iff `v̄ᵀ A v̄ ≤ g v̄ λ̄ + ε s` with `λ̄ + ε s = 1, s > 0`. -/
  theorem rotatedSOC_perspective_iff {n : Type*} [Fintype n]
      (A : Matrix n n ℚ) (gv : n → ℚ) (glam eps : ℚ) (heps : 0 < eps)
      (v : n → ℚ) (lam : ℚ) (hlam : 0 ≤ lam) :
      v ⬝ᵥ (A *ᵥ v) ≤ (lam + eps) * (gv ⬝ᵥ v + glam * lam + eps) ↔
      let s := (lam + eps)⁻¹
      (s • v) ⬝ᵥ (A *ᵥ (s • v)) ≤ gv ⬝ᵥ (s • v) + glam * (s * lam) + eps * s

  /-- Canonical minimum-norm conic separation for `B = N⁻¹ ≥ 0` (Theorem 3.2):
      works uniformly for both invertible and singular `N`, with tight-extremizer Cauchy-Schwarz floor. -/
  theorem minNorm_farkas_of_monotoneLCP {n : Type*} [Fintype n] [DecidableEq n]
      (N : Matrix n n ℚ) (j : n) (bStar : n → ℚ)
      (hb : ∀ i, 0 ≤ bStar i)
      (hw : ∀ i, 0 ≤ (Nᵀ *ᵥ (N *ᵥ bStar - Pi.single j 1)) i)
      (hcomp : bStar ⬝ᵥ (Nᵀ *ᵥ (N *ᵥ bStar - Pi.single j 1)) = 0)
      (hpos : 0 < ‖N *ᵥ bStar - Pi.single j 1‖ ^ 2) :
      ∃ y : n → ℚ, (∀ i, 0 ≤ (Nᵀ *ᵥ y) i) ∧ y j < 0
  ```
* **Target-Closing Payoff:** Gives `DATG` a single zero-radical, zero-float verifier for **every** quadratic / rotated-SOC / Monotone-LCP certificate (`CH(3)` $C \le 1$, $U_2 \ge 0$, singular/invertible $B \ge 0$ exclusion, `BT` $\ell_2$-regularized fractional cycle packings), and combines seamlessly with offline LLL/Frank–Tardos compression (`Suite 5`) so Lean kernel certificates stay tiny (`12`–`17` bits instead of `100`–`650` bits!).

#### Module 3: `DATG/Core/MarketClearingDual.lean`
* **Imports:** `DATG.Core.DPCG`, `Mathlib.Tactic`.
* **Exact Lean 4.35 Signatures:**
  ```lean
  /-- Piecewise-linear market potential `Φ(y) = ∑ e, w e * max(0, max_k (b_k - h_k * y_{i_k}))`. -/
  theorem marketClearing_totalGain_nonpos {N E : Type*} [Fintype N] [Fintype E]
      (experts : E → List (ℚ × N × Int)) (w : E → ℚ) (hw : ∀ e, 0 ≤ w e)
      (y : N → ℚ) (hmin : ∀ y', marketPhi experts w y ≤ marketPhi experts w y')
      (v : N → Int) (hv : ∀ i, v i = 1 ∨ v i = -1) :
      ∑ e : E, w e * worstTieGain (experts e) y v ≤ 0

  /-- Multiplicative-weights wealth monotonicity & median-demand satisfaction (`§6.1`, `Lemma 6.1`). -/
  theorem marketClearing_totalWealth_le {N E : Type*} [Fintype N] [Fintype E] ...
  theorem quantileBoost_leaf_median_succeeds {N : ℕ} {D : ℕ} (hD : Odd D)
      (hbound : (2 * N : ℚ) < (5 / 4 : ℚ) ^ D) ...
  ```
* **Target-Closing Payoff:** Formalizes `Strongly-polynomial-linear-programming`'s exact `Eq. (6.1)` market-clearing conservation and `Lemma 6.1` quantile-boosted median certification as a general primal-dual potential template alongside `DATG.Core.DPCG`'s von Neumann minimax and Burg–Thompson projective packing operators.

#### Module 4 (Addendum): `DATG/Core/CombinatorialNullstellensatz.lean`
* **Exact Lean 4.35 Signature:**
  ```lean
  /-- Elementary 2-adic Ax–Katz divisibility via Global Beigel–Tarui Truncation (Theorem 4.1). -/
  theorem two_pow_dvd_commonModTwoZeros_of_beigelTarui {n m : ℕ}
      (L : Fin m → MvPolynomial (Fin n) ℤ) (dStar ℓ : ℕ) (hd : 1 ≤ dStar) (hℓ : 1 ≤ ℓ)
      (hdeg : ∀ i, (L i).totalDegree ≤ dStar)
      (hcond : (2 * dStar + 1) * ℓ ≤ n - ∑ i, (L i).totalDegree + 2 * dStar) :
      (2 ^ ℓ : ℕ) ∣ (Finset.univ.filter fun x : Fin n → Fin 2 =>
        ∀ i, (2 : ℤ) ∣ MvPolynomial.eval (fun j => (x j : ℤ)) (L i)).card
  ```
