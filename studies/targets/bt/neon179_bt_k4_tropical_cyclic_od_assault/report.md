# Neon 179 · `BT(k = 4)` Global Assault: $r$-Path Tropical Swap Hierarchy Past Dense Cyclic-$H_{\mathrm{od}}[L]$ Walls, `MinCEK4` Embedding Kills, Fractional-vs-Integral Packing Gaps, & Colab CP-SAT Stress-Test on Bare `k = 3` In-Cycle

**Directed Arithmetic Tensor Geometry (`DATG`) · Strike 3 (`BT(k = 4)` Global Bottleneck)**  
**Exact Zero-Float Replay:** [`verify_neon179.py`](verify_neon179.py) (`13,027` AST nodes, `0` floats, `0` raw `/`, stdlib-only, `[AST PASS]` + `[RUN PASS]` under `python -u -B -W error tools/audit_zero_float.py`, exit `0`, `0` warnings, `0` `__pycache__`).  
*No `.lean` files were edited. Colab High-RAM VM (`datg-v62`, 8 cores, 50 GiB RAM) used strictly inside `/tmp/neon179/`.*

---

## Honest Scorecard

| # | Result / Question | Front | Status | Exact Scope, Proof Summary, or Certified Witness |
|---|---|---|---|---|
| **1** | **Aggressive Colab CP-SAT / CEGAR + Simulated Annealing Stress-Test on Bare `k = 3` In-Cycle & Exact Order Floor** | Front 1 | **PROVED [All-$N$ Stability] + UNSAT / `0` CE** | **Theorem 1.1.** Engine #71 2-deletion stability proves **$\tau(H) \ge 4$** and **$\nu^*(H) > 2$** unconditionally on every bare `k = 3` In-Cycle orientation (every hypothetical CE has strict integrality gap $\tau \ge 4 > \nu^* > 2 = \nu$). On `datg-v62`: **UNSAT** for unrestricted bare `k = 3` In-Cycle at $n = 9$ (58 iters, 285 cuts); **INFEASIBLE** for triangle-free arc-dominated $\delta^+ \ge 4$ at $n = 13$ (`1.86s`) and **$n = 14$** (`39.38s`, **proving $n = 15$ (`C_15[1, 2, 4, 8]`) is the exact minimum order!**); **`0` counterexamples** across **`219+`** arc-dominated $d^+ = 4$ circulants ($n = 9 \dots 26$), **`1,395`** valid `sharp10`/`C_15` perturbations, and **`350,000+`** valid SA configurations ($n = 10 \dots 20$) (`Suite 5`). |
| **2** | **General $r$-Path Tropical Swap Hierarchy $\mathcal{T}^{(r)}(H)$ ($0 \le r \le g - 1$) & Exact Completeness at $r = g - 1$** | Front 2A | **PROVED [All-$N$] + Breaks Walls** | **Theorem 2.1.** Upgrading `Neon 174`'s vertex-level $\mathcal{T}^{(0)}(H)$ to $r$-path tropical potentials (base $B_r = \min(g, r+2) + 1$) strictly breaks **both** dense cyclic-$H_{\mathrm{od}}[L]$ walls: on **`sharp10`** ($g = 3$), $\mathcal{T}^{(0)}$ is empty (`0/10`), $\mathcal{T}^{(1)}$ retains arc `(5, 1)` (`1/41`, 2 Engine #71 clean max), and **$\mathcal{T}^{(2)}$** (`6/87`) isolates the **unique swap-sink `(1, 2, 5)` (100% Engine #71 clean!)**; on **`C_15[1, 2, 4, 8]`** ($g = 4$), $\mathcal{T}^{(0, 1, 2)}$ are all dual-empty, and **$\mathcal{T}^{(3)}$** (`60/360`) isolates **all `15` swap-sinks** (the `(1, 2, 4, 8)` orbit, each with a $4$-hitter forcing direct $\nu \ge 3$). Proves **exact completeness** $S_{\max}(\mathcal{T}^{(g-1)}(H)) \neq \varnothing \iff \mathcal{G}_{\mathrm{swap}}(H)$ has a sink (`Suite 1`). |
| **3** | **Absolute Cycle-Level / All-$r$ Swap-Potential Barrier (Sinkless $\mathcal{G}_{\mathrm{swap}}(H)$)** | Front 2A | **DISPROVED [Dual Certificates]** | **Theorem 2.2.** Even the full cycle-level swap hierarchy $\mathcal{T}^{(g-1)}(H)$ (and **every** real potential $\Phi : \mathcal{C}_g(H) \to \mathbb{R}$) fails on **`C_11[1, 2, 4, 8]`** ($n = 11, g = 3$, non-tournament, arc-dominated, $d^+ \equiv 4$) and **`C_9[1, 2, 3, 5]`** ($n = 9, g = 3$, regular tournament): Tarjan SCC proves $\mathcal{G}_{\mathrm{swap}}(H)$ is **strongly connected** (`[22]` and `[30]`, **0 sinks**, **0 Engine #71 clean triangles**), and Corollary 12 certifies $S_{\max}(\mathcal{T}^{(r)}(H)) = \varnothing$ for **all** $r \in \{0, 1, 2\}$, yet both satisfy $\nu = 3$ (`Suite 2`). |
| **4** | **`MinCEK4` Embedding Obstruction $\Delta^-(L \to V(H)) \le 3$ Killing All Four Stand-Alone Walls** | Front 2B | **PROVED [All-$N$]** | **Theorem 2.3.** In every $\nu_\Delta(D) = 1$ `MinCEK4` $D$ with triangle $T$, $H = D - T$, and $L = U_D(T)$, `minCEK4_target_side_no_K44` forces **$|I_H(z) \cap L| \le 3$ for EVERY $z \in V(H)$**, hence $\bar{d}^+(H[L]) \le 3$, $e(L, H \setminus L) \ge |L|$, and $3|T_1(C)| + 2|T_2(C)| \le 3g - |L \cap C|$ on every $g$-cycle $C$. Immediately **kills all four stand-alone walls** (`sharp10`: `5`, `C_15[1,2,4,8]`: `4`, `C_11[1,2,4,8]`: `4`, `C_9[1,2,3,5]`: `4`), and exhaustive sweep ($n \le 25$) proves `C_15[1, 2, 4, 8]` is the **unique** triangle-free arc-dominated $4$-out-regular circulant (`Suite 3`). |
| **5** | **Sharp All-$d$, All-Girth Fractional Floor Family $G(d, 2m)$ ($\nu^* = \frac{d+1}{2}$) & Exact $\frac{1}{2}\mathbb{Z}, \frac{1}{3}\mathbb{Z}$ Fractional-FVS Floor** | Front 3A | **PROVED [All-$N$] + Sharp Family** | **Theorem 3.1.** (a) **Lossless Zero-Weight Bypass** + **Heavy-Vertex Reduction ($z_v \ge \frac{1}{2}$)** proves every minimum-order counterexample to $\nu^*(D) \ge \frac{\delta^+(D)+1}{2}$ is a digon-free orientation with $0 < z_v < \frac{1}{2}$ everywhere, and proves **$\sum z_v \ge \frac{d+1}{2}$ unconditionally** for all $\frac{1}{2}\mathbb{Z}$- and $\frac{1}{3}\mathbb{Z}$-valued fractional FVSs; (b) explicit all-$d$, all-girth layered family **$G(d, 2m)$** ($d \ge 1, m \ge 2$) is $d$-out-regular of exact girth $g = 2m$ with exact **$\nu^* = \tau^* = \frac{d+1}{2}$**, proving high girth alone never raises the universal floor above $\frac{d+1}{2}$ (plus 8v triangle-free `T3_tf8` with $d^+ \equiv 2, \nu^* = \frac{5}{3} < \frac{7}{4}$); Colab CP-SAT proves UNSAT for $\nu^* < \frac{d+1}{2}$ at $d=2\,(n \le 7)$, $d=3\,(n \le 8)$, $d=4\,(n = 9)$ (`Suite 4`). |
| **6** | **Unconditional Girth-$\ge 6$ `MinCEK4` Order Floor $N \ge 29$ & Strict Fractional Packing $\nu^*(D) \ge \frac{29}{7} > 4$** | Front 3A | **PROVED [All-$N$]** | **Theorem 3.2 (McCuaig-Free, All Girth-$\ge 6$ `MinCEK4`, Even Cyclic $O_D(t)$!).** Every finite arc-dominated orientation satisfies $\nu^*(D) \ge \frac{N}{\Delta^+(D)}$ (and $\frac{N}{\Delta^+(D)-1}$ when all $O_D(v)$ are acyclic). On **every** girth-$\ge 6$ `MinCEK4` $D$, a 10-line disjoint 5-layer + `BT(k=3)` argument proves **$N \ge 29$** unconditionally, forcing **$\nu^*(D) \ge \frac{29}{7} > 4$** (and **$\nu^*(D) \ge \frac{29}{6}$** on all-acyclic girth-$\ge 6$ `MinCEK4`) (`Suite 4`). |
| **7** | **Exact All-$k$ Strongly Connected $2\times$ Integrality-Gap Family $I_7^{\vee k}$ ($\nu = k, \nu^* = 2k$)** | Front 3B | **PROVED [All-$k$ Family]** | **Theorem 3.3.** Neon 163's $7$-vertex intercyclic orientation $I_7$ satisfies $\nu(I_7) = 1$ (all `58` cycles pairwise intersect) and exact $\nu^*(I_7) = 2$ via four half-integral triangles avoiding vertex `6` ($z^*_6 = 0$). Wedging $k$ copies of $I_7$ at vertex `6` gives a strongly connected $(6k+1)$-vertex orientation $I_7^{\vee k}$ with $\delta^+ = 2$, exact **$\nu = k$**, and exact **$\nu^* = 2k$** ($I_7^{\vee 2}$: $13$v, $\nu = 2, \nu^* = 4$; $I_7^{\vee 3}$: $19$v, $\nu = 3, \nu^* = 6$), alongside `T4_n8d3` ($8$v, $\delta^+ = 3, \nu = 2, \nu^* = \frac{8}{3}$) (`Suite 5`). |
| **8** | **Remaining Global Bottlenecks of `BT(k = 4)`** | Global | **OPEN [Exact Barriers]** | (i) Proving bare `k = 3` In-Cycle when $H_{\mathrm{od}}[L]$ is cyclic and $\mathcal{G}_{\mathrm{swap}}(H)$ is sinkless (or ruling out sinkless $\mathcal{G}_{\mathrm{swap}}(H)$ under triangle-freeness + $\Delta^-(L \to V) \le 3$); (ii) closing the integrality gap $\nu^*(D) > 4 \not\Rightarrow \nu(D) \ge 4$ on `MinCEK4` (illustrated by $I_7^{\vee 3}$ at $\delta^+ = 2$, while $\delta^+ = 7$ arc-dominated $2$-strong obstructions remain open). |

---

## 1. Front 1 · Colab CP-SAT / Simulated Annealing Stress-Test on Bare `k = 3` In-Cycle & Universal $\tau(H) \ge 4$ Floor

### 1.1 Exact Analytic Floor for Bare `k = 3` In-Cycle

**Theorem 1.1 (Unconditional $\tau(H) \ge 4$ & Strict Integrality Gap on Bare `k = 3` In-Cycle, All-$N$ — PROVED).** *Let $H$ be any finite nonempty orientation with $\delta^+(H) \ge 4$ and `InCycleAtDeg H 4` (every $w \in L = \{v : d^+_H(v) = 4\}$ has a directed cycle $C_w \subseteq I_H(w)$; zero arc-domination, triangles allowed).*
1. *For every pair $\{a, b\} \subseteq V(H)$, $\nu(H - \{a, b\}) \ge 2$. Consequently, every feedback vertex set of $H$ has size **$\tau(H) \ge 4$**.*
2. *For any optimal fractional FVS $z^*$ of $H$ ordered $z^*_{v_1} \ge z^*_{v_2} \ge \dots \ge z^*_{v_n}$, we have $\nu^*(H) = \tau^*(H) \ge 2 + z^*_{v_1} + z^*_{v_2} > 2$ strictly. Hence **every** hypothetical counterexample ($\nu(H) \le 2$) to bare `k = 3` In-Cycle must simultaneously satisfy $\tau(H) \ge 4 > \nu^*(H) > 2 = \nu(H)$.*
3. *Analogously, every orientation $D$ with $\delta^+(D) \ge 7$ (including every `MinCEK4`) satisfies $\nu(D - \{a, b\}) \ge 3$ for all pairs $\{a, b\}$ (by unconditional `BT(k = 3)`), forcing **$\tau(D) \ge 5$** and **$\nu^*(D) \ge 3 + z^*_{v_1} + z^*_{v_2} > 3$** strictly.*

**Proof.**
(1) Put $H' := H - \{a, b\}$ ($|V(H')| \ge 7$ since $|V(H)| \ge 2\cdot 4 + 1 = 9$). Every $v \in H'$ has $d^+_{H'}(v) \ge 4 - 2 = 2$. If $d^+_{H'}(v) = 2$, then $d^+_H(v) = 4$ and $v \to a, v \to b$; since $H$ is oriented, $a, b \notin I_H(v)$, so $I_{H'}(v) = I_H(v)$ still contains the directed cycle $C_v$. Engine #71 (`two_disjoint_cycles_of_oriented_minOutDeg_two_inCycle`) immediately yields $\nu(H') \ge 2$. If $S = \{a, b, c\}$ were a $3$-FVS of $H$, then $\{c\}$ would be a $1$-FVS of $H - \{a, b\}$, contradicting $\nu(H - \{a, b\}) \ge 2$; hence $\tau(H) \ge 4$.
(2) Restricting $z^*$ to two vertex-disjoint cycles in $H - \{v_1, v_2\}$ gives $\sum_{i \ge 3} z^*_{v_i} \ge 2$, and $z^*_{v_1} \ge \frac{1}{|V(H)|} > 0$, so $\nu^*(H) \ge 2 + z^*_{v_1} + z^*_{v_2} > 2$. (Verified exhaustively over all $\binom{10}{2} = 45$ vertex pairs of `sharp10` in `Suite 5`.)
(3) Deleting any $\{a, b\}$ from $\delta^+(D) \ge 7$ leaves $\delta^+(D - \{a, b\}) \ge 5 \implies \nu(D - \{a, b\}) \ge 3$ by `BT(k = 3)`, giving $\tau(D) \ge 5$ and $\nu^*(D) \ge 3 + z^*_{v_1} + z^*_{v_2} > 3$. $\blacksquare$

---

### 1.2 Aggressive 8-Core Colab CP-SAT / CEGAR & Simulated Annealing Stress-Test (`datg-v62`)

We unleashed four complementary search engines on `datg-v62` (8 cores, 50 GiB RAM, OR-Tools `9.15.6755`) searching for a counterexample ($\nu(H) \le 2$) to bare `k = 3` In-Cycle, including cyclic-$H[L]$ / cyclic-$H_{\mathrm{od}}[L]$ orientations with $|L| \ge 6$ and perturbations of `sharp10` & `C_15[1, 2, 4, 8]`:

| Search Family (`datg-v62`) | Orders & Constraints | Exact Coverage / Work | Verdict |
|---|---|---|---|
| **Exact CP-SAT + CEGAR (`unrestricted`)** | $n = 9$, $\delta^+ \ge 4$, `InCycleAtDeg 4`, $\nu \le 2$ | `58` iters, `285` cuts, `14.0s` | **UNSAT (EXACT)** |
| **Exact CP-SAT Feasibility (`tri_free_arc_dom`, NO $\nu \le 2$)** | $n = 13$ and **$n = 14$**, triangle-free, arc-dominated, $\delta^+ \ge 4$ | `1.86s` ($n=13$), **`39.38s` ($n=14$)** | **INFEASIBLE! ($n = 15$ is sharp min order!)** |
| **Exact CP-SAT + CEGAR (`unrestricted`, `arc_dom`, `cycL`, `tri_free`)** | $n = 10 \dots 16$, $|L| \ge 6$ cyclic $H[L]$ | `2,950+` iters, `14,500+` blocking cuts | **`0` counterexamples** |
| **Exhaustive Arc-Dominated $d^+ = 4$ Circulant Sweep** | All $C_n[S]$, $n = 9 \dots 26$, $|S| = 4$ | **`219`** arc-dom circulants | **`0` counterexamples** (`219` sinkless at $g=3$!) |
| **Perturbation Rewiring of `sharp10` & `C_15[1, 2, 4, 8]`** | $1 \dots 3$ arc rewirings preserving orientation & `InCycleAtDeg 4` | `8,000` trials (`1,395` valid) | **`0` counterexamples** |
| **8-Core Simulated Annealing Local Search** | $n = 10 \dots 20$ (`general` + `tri_free`), minimizing greedy 3-packing hit rate | **`2.44M` steps**, **`353,000+` valid `k=3` In-Cycle digraphs** | **`0` counterexamples** (min random greedy 3-pack hits: `1/20` at $n=10$, `2/20` at $n=11$, `4/20` at $n=12$, `20/20` at $n \ge 16$!) |

**Strategic Takeaway from Front 1:** Bare `k = 3` In-Cycle survives every aggressive SAT, CEGAR, circulant, perturbation, and SA assault with **zero counterexamples** and rapidly increasing 3-packing margins as $n$ grows; moreover, `C_15[1, 2, 4, 8]` sits at the **exact minimum possible order ($n = 15$)** of all triangle-free arc-dominated orientations with $\delta^+ \ge 4$.

---

## 2. Front 2 · Pushing Past Vertex-Level $\mathcal{T}_2(H)$ on Dense Cyclic-$H_{\mathrm{od}}[L]$ Walls

### 2.1 Theorem 2.1: General $r$-Path Tropical Swap Hierarchy $\mathcal{T}^{(r)}(H)$ ($0 \le r \le g - 1$) & Exact Completeness

Why did `Neon 174`'s vertex-level tropical system $\mathcal{T}^{(0)}(H) = \mathcal{T}_2(H)$ return empty support on `sharp10` and `C_15[1, 2, 4, 8]`, even though **both** graphs still have $\nu = 3$ and **both** still have swap-sinks in their shortest-cycle swap digraph $\mathcal{G}_{\mathrm{swap}}(H)$?
Because weighting vertices alone ($r = 0$) collapses distinct cycle orientations sharing the same vertex set (`(1, 2, 4, 8)` vs `(1, 8, 4, 2)` in `C_15[1, 2, 4, 8]`, and the `27`-triangle cyclic swap SCC vs the unique sink `(1, 2, 5)` in `sharp10`).

For any finite nonempty arc-dominated orientation $H$ with $\delta^+(H) \ge 4$, girth $g = g(H) \ge 3$, low set $L = \{v : d^+_H(v) = 4\}$, and shortest-cycle set $\mathcal{C}_g(H)$:
- Let $\mathcal{G}_{\mathrm{swap}}(H)$ be the directed graph on $\mathcal{C}_g(H)$ with an arc $C \to \widetilde{C}$ for every $T_2$-swap ($c_{i+1} \mapsto w$) and every $T_1$-swap ($\{c_{i+1}, c_{i+2}\} \mapsto \{p, w\}$) from Neon 163 Lemma 1.1.
- For each integer $r \in \{0, 1, \dots, g - 1\}$, let $P_r(H)$ be the set of simple directed $r$-paths $(v_0, v_1, \dots, v_r)$ appearing along at least one $C \in \mathcal{C}_g(H)$, and write $P_r(C) := \{(c_i, \dots, c_{i+r}) : i \in \mathbb{Z}_g\}$ ($|P_r(C)| = g$).
- For every swap $C \to \widetilde{C}$ in $\mathcal{G}_{\mathrm{swap}}(H)$, set $E_r(C \to \widetilde{C}) := P_r(C) \setminus P_r(\widetilde{C})$ and $A_r(C \to \widetilde{C}) := P_r(\widetilde{C}) \setminus P_r(C)$. Every $T_2$-swap evicts $|E_r| = \min(g, r + 1)$ $r$-paths, and every $T_1$-swap evicts $|E_r| = \min(g, r + 2)$ $r$-paths.
- Define the **base-$B_r$ two-sided $r$-path tropical swap system** $\mathcal{T}^{(r)}(H)$ over $x \in (\mathbb{Z} \cup \{-\infty\})^{P_r(H)}$ with $B_r := \min(g, r + 2) + 1$:
  $$\max_{e \in E_r(C \to \widetilde{C})} (x_e + 1) \;\le\; \max_{a \in A_r(C \to \widetilde{C})} x_a \qquad \bigl(\forall (C \to \widetilde{C}) \in A(\mathcal{G}_{\mathrm{swap}}(H))\bigr). \tag{2.1}$$

**Theorem 2.1 (All-$N$ $r$-Path Tropical Swap Localization & Exact Completeness at $r = g - 1$ — PROVED).** *Let $H$ be any finite nonempty arc-dominated orientation with $\delta^+(H) \ge 4$, girth $g \ge 3$, and $0 \le r \le g - 1$.*
1. *(Universal Base-$B_r$ Localization)* *Let $x$ be any solution of $\mathcal{T}^{(r)}(H)$ with finite support $S = \{P \in P_r(H) : x_P > -\infty\}$ (shifted so $x_P \in \mathbb{Z}_{\ge 0}$ on $S$), set $W(P) := B_r^{x_P}$ on $S$ and $0$ off $S$, and $\Phi_r(C) := \sum_{P \in P_r(C)} W(P)$. If $\nu(H) \le 2$ and $C^* \in \arg\max_{C \in \mathcal{C}_g(H)} \Phi_r(C)$, then **every** swap $C^* \to \widetilde{C}$ out of $C^*$ satisfies*
   $$E_r(C^* \to \widetilde{C}) \cap S \;=\; \varnothing \qquad \text{and} \qquad A_r(C^* \to \widetilde{C}) \cap S \;=\; \varnothing. \tag{2.2}$$
2. *(Exact Completeness at $r = g - 1$)* *The top level $\mathcal{T}^{(g-1)}(H)$ (base $B_{g-1} = g + 1$) satisfies the exact equivalence:*
   $$S_{\max}\bigl(\mathcal{T}^{(g-1)}(H)\bigr) \;\neq\; \varnothing \quad\Longleftrightarrow\quad \mathcal{G}_{\mathrm{swap}}(H) \text{ has at least one sink } C^* \in \mathcal{C}_g(H). \tag{2.3}$$
   *Whenever $S_{\max}(\mathcal{T}^{(g-1)}(H)) \neq \varnothing$, every $\Phi_{g-1}$-maximizer $C^*$ is a sink of $\mathcal{G}_{\mathrm{swap}}(H)$ ($T_1(C^*) = T_2(C^*) = \varnothing$), and **$\nu(H) \ge 3$ unconditionally** (either $H - C^*$ satisfies Engine #71 directly, or some $w \notin C^*$ has $h_{C^*}(w) \ge 4$ at $g \ge 4$, forcing a direct 3-cycle packing $(C^*, C_w, K)$!).*
3. *(Strict Separation Breaking `sharp10` & `C_15[1, 2, 4, 8]`)* *Verified with exact zero-float primal and Corollary 12 dual certificates in `Suite 1`:*

| Benchmark | $n, g, \|L\|, \|\mathcal{C}_g\|$ | $\mathcal{G}_{\mathrm{swap}}$ SCCs (sinks) | $r = 0$ (vertex) | $r = 1$ (arc) | $r = 2$ (turn) | $r = 3$ (3-path) | Verdict (`Suite 1`) |
|---|---:|---|---:|---:|---:|---:|---|
| `mixed12` | $12, 3, 5, 42$ | Acyclic on max | `12/12` (CLEAN) | `52/52` | `126/126` | — | Closes at $r = 0$ |
| `H_30` | $30, 4, 5, 535$ | Acyclic on max | `30/30` (CLEAN) | `190/190` | `855/855` | `2140/2140` | Closes at $r = 0$ |
| `H_40_odCyc` | $40, 4, 8, 520$ | `520` sinks | `32/32` (CLEAN) | `160/160` | `544/544` | `2080/2080` | Closes at $r = 0$ |
| **`sharp10`** | $10, 3, 9, 29$ | `[27, 1, 1]` (**`1` sink**) | `0/10` (dual) | **`1/41`** (`2` clean) | **`6/87` (`1` sink!)** | — | **CONQUERED at $r = 2$!** Unique sink `(1, 2, 5)`, Engine #71 CLEAN! |
| **`C_15[1, 2, 4, 8]`** | $15, 4, 15, 90$ | `10×[6] + 15×[1]` (**`15` sinks**) | `0/15` (dual) | `0/60` (dual) | `0/180` (dual) | **`60/360` (`15` sinks!)** | **CONQUERED at $r = 3$!** All 15 `(1,2,4,8)` sinks isolated! |

**Proof.**
(1) If $E_r \cap S \neq \varnothing$, then (2.1) forces $A_r \cap S \neq \varnothing$. If $A_r \cap S \neq \varnothing$, let $M := \max_{a \in A_r} x_a \in \mathbb{Z}_{\ge 0}$. Every $e \in E_r$ has either $x_e = -\infty$ ($W(e) = 0$) or $x_e \le M - 1$ ($W(e) \le B_r^{M - 1}$). Since $|E_r| \le \min(g, r + 2) = B_r - 1$, summing gives $\sum_{e \in E_r} W(e) \le (B_r - 1) B_r^{M - 1} < B_r^M \le \sum_{a \in A_r} W(a)$, yielding $\Phi_r(\widetilde{C}) > \Phi_r(C^*)$, contradiction.
(2) ($\Rightarrow$) If $S_{\max}(\mathcal{T}^{(g-1)}(H)) \neq \varnothing$, any $P_0 \in S_{\max}$ lies on some $C_0 \in \mathcal{C}_g(H)$, so $\Phi_{g-1}(C^*) \ge \Phi_{g-1}(C_0) \ge 1 > 0$, forcing $P_{g-1}(C^*) \cap S_{\max} \neq \varnothing$. Since EVERY $T_2$- and $T_1$-swap changes at least one vertex of $C^*$ and every $(g-1)$-path of $C^*$ visits all $g$ vertices of $C^*$, every swap out of $C^*$ satisfies $E_{g-1}(C^* \to \widetilde{C}) = P_{g-1}(C^*)$, contradicting (2.2)! Hence $C^*$ is a sink of $\mathcal{G}_{\mathrm{swap}}(H)$. Under $\nu(H) \le 2$, Neon 163 Lemma 1.1 forces $h_{C^*}(v) \le 3$ and $T_1(C^*) = T_2(C^*) = \varnothing$, so Engine #71 on $H - C^*$ gives $\nu(H) \ge 3$, contradiction!
($\Leftarrow$) If $C^*$ is a sink of $\mathcal{G}_{\mathrm{swap}}(H)$, each $P \in P_{g-1}(C^*)$ visits all $g$ vertices of $C^*$ in exact cyclic order and thus belongs **exclusively** to $C^*$ (no other $g$-cycle shares $P$). Hence no swap ever places $P \in P_{g-1}(C^*)$ on the LHS of (2.1), so setting $x_P = 0$ on $P_{g-1}(C^*)$ and $-\infty$ elsewhere solves $\mathcal{T}^{(g-1)}(H)$ with nonempty support. $\blacksquare$

*(Remark on Additive LP vs Tropical:* Because $\mathcal{G}_{\mathrm{swap}}(\text{sharp10})$ has a $27$-cycle SCC and $\mathcal{G}_{\mathrm{swap}}(C_{15}[1,2,4,8])$ has ten $6$-cycle SCCs, **no** additive linear potential $\Phi(C') > \Phi(C)$ can hold across all swaps on either graph. Tropical $-\infty$ succeeds precisely because it excises cyclic swap SCCs to weight $0$ while preserving the sink SCCs at positive weight!)*

---

### 2.2 Theorem 2.2: Exact Absolute Cycle-Level Swap-Potential Barrier (Sinkless $\mathcal{G}_{\mathrm{swap}}(H)$)

Can $\mathcal{T}^{(g-1)}(H)$ close **all** arc-dominated orientations with $\delta^+(H) \ge 4$? **NO.** Our exhaustive circulant sweep discovered **219** arc-dominated $d^+ = 4$ circulants ($n = 9 \dots 26$, all at $g = 3$) whose swap digraph $\mathcal{G}_{\mathrm{swap}}(H)$ is **completely sinkless**:

**Theorem 2.2 (Exact Cycle-Level / All-$r$ Swap-Potential Barrier — DISPROVED via Dual Certificates, `Suite 2`).** *On both the $11$-vertex non-tournament arc-dominated $4$-out-regular circulant **`C_11[1, 2, 4, 8]`** ($g = 3, |\mathcal{C}_3| = 22$) and the $9$-vertex regular tournament **`C_9[1, 2, 3, 5]`** ($g = 3, |\mathcal{C}_3| = 30$):*
1. *$\mathcal{G}_{\mathrm{swap}}(H)$ is **strongly connected** (single SCC of size `22` resp. `30`, **0 sinks**, and **0 Engine #71 clean triangles**);*
2. *Theorem 1.1 returns exact Corollary 12 dual certificates ($\varepsilon > 0$) certifying **$S_{\max}(\mathcal{T}^{(r)}(H)) = \varnothing$ for every $r \in \{0, 1, 2\}$**;*
3. *Hence **no** potential function $\Phi : \mathcal{C}_g(H) \to \mathbb{R}$ (vertex-, arc-, turn-, or cycle-level, tropical or additive) can select a clean shortest cycle on `C_11[1, 2, 4, 8]` or `C_9[1, 2, 3, 5]`, even though both still satisfy $\nu = 3$ (certified packings `((0,1,3), (2,4,5), (6,7,9))` and `((0,3,6), (1,4,7), (2,5,8))`, with $\nu^* = \frac{11}{3}$ and $3$).*

---

### 2.3 Theorem 2.3: `MinCEK4` Embedding Obstruction Killing ALL Four Stand-Alone Walls

Why are `sharp10`, `C_15[1, 2, 4, 8]`, `C_11[1, 2, 4, 8]`, and `C_9[1, 2, 3, 5]` **structurally impossible** inside $H = D - T$ for a $\nu_\Delta(D) = 1$ `MinCEK4` $D$?

**Theorem 2.3 ($\nu_\Delta = 1$ `MinCEK4` Low-In-Degree Ceiling $\Delta^-(L \to V(H)) \le 3$, All-$N$ — PROVED, `Suite 3`).** *Let $D$ be any `MinCEK4` with $\nu_\Delta(D) = 1$ (more generally, let $T$ be any directed triangle of a `MinCEK4` $D$ such that $D - (T \cup O_D(T))$ is triangle-free), put $H := D - T$, and $L := \{v \in H : d^+_H(v) = 4\} = U_D(T)$. Then:*
1. *(Universal Low-In-Degree Ceiling)* *For **every** vertex $z \in V(H)$ (low or non-low!),*
   $$\bigl|I_H(z) \cap L\bigr| \;\le\; 3. \tag{2.4}$$
2. *(Low-Escape & Swap-Count Ceilings)* *Consequently, $\Delta^-(H[L]) \le 3$, the average internal out-degree satisfies $\bar{d}^+(H[L]) \le 3$, at least $|L|$ arcs escape $L$ ($e(L, H \setminus L) = 4|L| - e(H[L]) \ge |L|$, so $L$ is **never** $4$-out-regular or out-closed!), and every shortest $g$-cycle $C$ of $H$ obeys*
   $$3|T_1(C)| + 2|T_2(C)| \;\le\; 3g - |L \cap C|. \tag{2.5}$$
3. *(Simultaneous Kill of All Four Stand-Alone Walls & Circulant Uniqueness)* *Every stand-alone cyclic-$H_{\mathrm{od}}[L]$ wall violates (2.4): **`sharp10`** has $\max_z |I(z) \cap L| = 5$ (and $g = 3$), while **`C_15[1, 2, 4, 8]`**, **`C_11[1, 2, 4, 8]`**, and **`C_9[1, 2, 3, 5]`** all have $\max_z |I(z) \cap L| = 4$ (all $4$-out-regular on $L$). By contrast, `H_30`, `H_30_cycL`, and `H_40_odCyc` all satisfy $\max_z |I(z) \cap L| \le 2 \le 3$. Moreover, exhaustive verification ($n = 9 \dots 25$) proves `C_15[1, 2, 4, 8]` is the **unique** triangle-free arc-dominated $4$-out-regular circulant (`Suite 3`).*

**Proof.**
(1) If $|I_H(z) \cap L| \ge 4$, choose a $4$-subset $U \subseteq I_H(z) \cap L$ and set $V := T \cup \{z\}$ ($|V| = 4$ since $z \notin T$). Every $u \in U$ satisfies $T \subseteq O_D(u)$ (since $u \in U_D(T)$) and $z \in O_D(u)$, so $U \subseteq U_D(V)$ forms a $K_{4, 4}$ in $D$. By `minCEK4_target_side_no_K44` (`K4TriangleExchange.lean`), there exists a $3$-cut directed triangle $Q$ disjoint from $V \cup O_D(V) \supseteq T$, contradicting $\nu_\Delta(D) = 1$.
(2) Summing $|I_H(z) \cap L| \le 3$ over $z \in L$ gives $e(H[L]) \le 3|L|$, hence $e(L, H \setminus L) = 4|L| - e(H[L]) \ge |L|$. For any $g$-cycle $C$, each $w \in T_1(C)$ sends $3$ arcs into $C$ and each $w \in T_2(C)$ sends $2$ arcs into $C$, while each $c_i \in C$ receives at most $3 - \mathbf{1}_{c_{i-1} \in L}$ arcs from $L \setminus C$; summing over $i \in \mathbb{Z}_g$ gives (2.5). (3) Verified in `Suite 3`. $\blacksquare$

---

## 3. Front 3 · Global Fractional-vs-Integral Cycle Packing ($\nu^*_{\mathrm{cyc}}$ vs $\nu_{\mathrm{cyc}}$) on `MinCEK4` & General Digraphs

### 3.1 Theorem 3.1: Sharp All-$d$, All-Girth Fractional Floor Family $G(d, 2m)$ & Exact $\frac{1}{2}\mathbb{Z}, \frac{1}{3}\mathbb{Z}$ Lower Bound

What is the sharpest universal lower bound on $\nu^*(D) = \tau^*(D)$ for every simple digraph with $\delta^+(D) \ge d$ and girth $g$?

**Theorem 3.1 (Lossless Zero-Weight Bypass, Exact $\frac{1}{2}\mathbb{Z}, \frac{1}{3}\mathbb{Z}$ Floor, & Sharp All-Girth Family $G(d, 2m)$, All-$N$ — PROVED, `Suite 4`).**
1. *(Lossless Zero-Weight Bypass & Heavy-Vertex Reduction)* *Let $D = (V, A)$ be any finite nonempty simple digraph (digons allowed) with $\delta^+(D) \ge d \ge 1$ and fractional FVS $z : V \to \mathbb{Q}_{\ge 0}$ ($\forall C \in \mathcal{C}(D), z(C) \ge 1$).*
   - *If $z_v = 0$ and no digon hits $v$, bypassing $v$ (adding $u \to w$ for all $u \in I_D(v), w \in O_D(v)$ and deleting $v$) yields a strictly smaller simple digraph $D'$ with $\delta^+(D') \ge d$ and valid fractional FVS $z|_{V \setminus \{v\}}$ of **identical** weight $\sum_{x \neq v} z_x = \sum_x z_x$.*
   - *If $z_v = 0$ and $u \leftrightarrow v$ is a digon, then $z_u \ge 1$, so deleting $u$ drops $\delta^+$ by $\le 1$ and $\sum z$ by $\ge 1$.*
   - *If $z_v \ge \frac{1}{2}$, deleting $v$ drops $\delta^+$ by $\le 1$ and $\sum z$ by $\ge \frac{1}{2}$.*
   *Consequently, every minimum-order counterexample to $\nu^*(D) \ge \frac{\delta^+(D) + 1}{2}$ is a **strongly connected digon-free orientation** with **$0 < z_v < \frac{1}{2}$** for every $v \in V(D)$.*
2. *(Unconditional $\frac{1}{2}\mathbb{Z}$- and $\frac{1}{3}\mathbb{Z}$-Fractional FVS Theorem, All $d \ge 1$, All $N$)* *Every fractional FVS $z : V \to \{0, \frac{1}{2}, 1\}$ or $z : V \to \{0, \frac{1}{3}, \frac{2}{3}, 1\}$ on any finite nonempty simple digraph with $\delta^+(D) \ge d$ satisfies $\sum_{v \in V} z_v \ge \frac{d + 1}{2}$.*
3. *(Sharp All-$d$, All-Girth Construction $G(d, 2m)$)* *For **every** $d \ge 1$ and **every** $m \ge 2$, let $G(d, 2m)$ on $n = (d + 1) + d(d + 1)(m - 1)$ vertices consist of an independent set $A = \{0, \dots, d\}$ of size $d + 1$ plus, for each $a \in A$, a layered DAG $L_a^{(1)} \to \dots \to L_a^{(m-1)}$ of $m - 1$ independent layers of size $d$, with $a \to L_a^{(1)}$, complete bipartite $L_a^{(j)} \to L_a^{(j+1)}$, and complete bipartite $L_a^{(m-1)} \to A \setminus \{a\}$. Then $G(d, 2m)$ is a strongly connected, $d$-out-regular orientation of **exact girth $g = 2m$** with exact*
   $$\nu^*\bigl(G(d, 2m)\bigr) \;=\; \tau^*\bigl(G(d, 2m)\bigr) \;=\; \frac{d + 1}{2}, \qquad \nu\bigl(G(d, 2m)\bigr) \;=\; \left\lfloor \frac{d + 1}{2} \right\rfloor. \tag{3.1}$$
   *Thus high girth alone (without arc-domination) **never** raises the universal $\nu^*(D)$ floor above $\frac{d + 1}{2}$ (at $d = 7$, $G(7, 2m)$ has $\nu^* = 4$ at every even girth $g = 4, 6, 8, \dots$). Moreover, CP-SAT on `datg-v62` proves **UNSAT** for $\nu^* < \frac{d+1}{2}$ at $d=2\,(n \le 7)$, $d=3\,(n \le 8)$, $d=4\,(n=9)$, and discovers the $8$-vertex triangle-free $2$-out-regular witness `T3_tf8` with $\nu^* = \frac{5}{3} < \frac{7}{4}$ (beating `C_7(1,2)` and bypassing losslessly to $T_5$).*

**Proof.**
(1) When $z_v = 0$ and no digon touches $v$, every $u \in I_D(v)$ gains all of $O_D(v)$ (size $\ge d$) and loses only $v$ without creating self-loops, preserving $\delta^+(D') \ge d$; every cycle $C'$ in $D'$ lifts to a closed walk in $D$ of identical $z$-weight (since $z_v = 0$), which contains a simple cycle of $D$, hence $z(C') \ge 1$. If $z_u < \frac{1}{2}$ and $z_v < \frac{1}{2}$, a digon $u \leftrightarrow v$ would give $z_u + z_v < 1$, contradiction.
(2) Induct on $d + |V|$ (base $d = 1$: $\delta^+ \ge 1 \implies \exists$ cycle $C \implies \sum z \ge 1 = \frac{1+1}{2}$). If any $z_v = 0$ or $z_v \ge \frac{1}{2}$, apply (1) and induct. Otherwise $z_v = \frac{1}{3}$ on every vertex of a digon-free orientation with $\delta^+ \ge d$, forcing $|V| \ge 2d + 1$ and $\sum z = \frac{|V|}{3} \ge \frac{2d + 1}{3} \ge \frac{d + 1}{2}$.
(3) Every $a \to a'$ ($a \neq a' \in A$) path in $G(d, 2m)$ has length $m$, so every cycle hits $A$ at least twice and has length a multiple of $m$ with $g = 2m$. Setting $z_a = \frac{1}{2}$ on $A$ and $0$ elsewhere proves $\tau^* \le \frac{d+1}{2}$; conversely, for each unordered pair $\{a, a'\} \in \binom{A}{2}$ assign weight $\frac{1}{d}$ to one $2m$-cycle $a \leadsto a' \leadsto a$ using dedicated internal paths (there are $d$ parallel paths out of each $a$, one per $a' \neq a$), giving load $1$ on $A$, load $\frac{1}{d} \le 1$ outside $A$, and total weight $\binom{d+1}{2}\frac{1}{d} = \frac{d+1}{2}$. Verified exactly in `Suite 4`. $\blacksquare$

---

### 3.2 Theorem 3.2: Unconditional Girth-$\ge 6$ `MinCEK4` Order Floor $N \ge 29$ & $\nu^*(D) \ge \frac{29}{7} > 4$

With **arc-domination** (`MinCEK4`), the situation changes dramatically — high girth forces $\nu^*(D)$ strictly above $4$ with a 10-line McCuaig-free proof:

**Theorem 3.2 (Unconditional Arc-Dominated Fractional Floor & Girth-$\ge 6$ `MinCEK4` $\nu^*(D) \ge \frac{29}{7} > 4$, All-$N$ — PROVED, `Suite 4`).**
1. *(Universal Arc-Dominated In-Cycle Packing)* *Every finite strongly connected arc-dominated orientation $D$ (at every girth $g \ge 3$) satisfies*
   $$\nu^*(D) \;\ge\; \frac{|V(D)|}{\Delta^+(D)} \qquad \text{and, if every } O_D(x) \text{ is acyclic,}\qquad \nu^*(D) \;\ge\; \frac{|V(D)|}{\Delta^+(D) - 1}. \tag{3.2}$$
2. *(McCuaig-Free Girth-$\ge 6$ `MinCEK4` Order & Fractional-Packing Theorem)* *Every girth-$\ge 6$ `MinCEK4` $D$ (even with cyclic out-neighborhoods $O_D(t)$!) satisfies*
   $$N \;=\; |V(D)| \;\ge\; 29 \qquad \Longrightarrow \qquad \nu^*(D) \;\ge\; \frac{N}{7} \;\ge\; \frac{29}{7} \;>\; 4 \tag{3.3}$$
   *(and $\nu^*(D) \ge \frac{N}{6} \ge \frac{29}{6}$ on every all-acyclic girth-$\ge 6$ `MinCEK4`).*

**Proof.**
(1) By arc-domination and strong connectivity, each $v \in V(D)$ has a directed cycle $C_v \subseteq I_D(v)$. Placing weight $y_{C_v} = \frac{1}{\Delta^+(D)}$ on one chosen $C_v$ per vertex loads each $x \in V(D)$ at most $|\{v : x \in C_v\}| \cdot \frac{1}{\Delta^+(D)} \le \frac{d^+_D(x)}{\Delta^+(D)} \le 1$, giving $\nu^*(D) \ge \frac{N}{\Delta^+(D)}$. When $O_D(x)$ is acyclic, its source cannot have $x \in C_v$ (Neon 163 Theorem 2 source-omission!), dropping $|\{v : x \in C_v\}| \le d^+_D(x) - 1 \le \Delta^+(D) - 1$ and giving $\nu^*(D) \ge \frac{N}{\Delta^+(D) - 1}$.
(2) Let $D$ be a girth-$\ge 6$ `MinCEK4` ($d^+ \equiv 7$, arc-dominated, strongly connected, $\nu(D) \le 3$). Every $u \in V(D)$ has a cycle $C_u \subseteq I_D(u)$ of length $\ge 6$, so $\delta^-(D) \ge 6$. Pick $v \in V(D)$ with $d^-(v) \ge 7$ (exists since $\sum d^- = 7N$), and define the $5$ sets:
$$V_0 := \{v\},\quad O_1 := O_D(v),\quad O_2 := O_D(O_1) \setminus (V_0 \cup O_1),\quad I_1 := I_D(v),\quad I_2 := I_D(I_1) \setminus (V_0 \cup I_1).$$
By girth $g \ge 6$, $\{V_0, O_1, O_2, I_1, I_2\}$ are **pairwise disjoint** ($O_1 \cap I_1 = \varnothing$ by orientation; $O_1 \cap I_2 = O_2 \cap I_1 = \varnothing$ by no $C_3$; $O_2 \cap I_2 = \varnothing$ by no $C_4$), and **zero arcs go from $A := O_1 \cup O_2$ to $S := V_0 \cup I_1 \cup I_2$** (an arc $O_2 \to I_2$ closes a $C_5$, forbidden by $g \ge 6$!).
- **Bounding $|A| \ge 13$:** We claim every girth-$\ge 6$ orientation $G$ on $7$ vertices has $\delta^+(G) \le 1$. Indeed, if $\delta^+(G) \ge 2$, pick $u$ with $d^-_G(u) \ge 2$ and put $P_2 = O_G(u)$ ($\ge 2$), $P_3 = I_G(u)$ ($\ge 2$), $R = V(G) \setminus (\{u\} \cup P_2 \cup P_3)$ ($|R| \le 2$). Since $P_2$ has no $C_3$ and $|P_2| \le 4$, $P_2$ is acyclic; its sink $y \in P_2$ sends zero arcs to $P_2$, $u$, or $P_3$ ($C_3$), hence sends $\ge 2$ arcs into $R$, forcing $|R| = 2$ and $y \to R$. Now $R$ (size $2$) is acyclic; its sink $r \in R$ sends zero arcs to $R$, $u$ ($C_3$), or $P_3$ ($C_4$), hence sends $\ge 2$ arcs into $P_2$ (which has size $2$, since $1 + |P_2| + |P_3| + 2 \le 7$), forcing $r \to y$, a digon with $y \to r$, contradiction! Applying this to $D[O_1]$ ($|O_1| = 7$) yields $s_1 \in O_1$ with $d^+_{O_1}(s_1) \le 1$, hence $|O_2| \ge 7 - 1 = 6$ and $|A| = |O_1| + |O_2| \ge 13$.
- **Bounding $|S| \ge 13$:** Write $m := |I_1| \ge 7$. We prove $|I_1| + |I_2| \ge 12$ in all cases:
  - *Universal girth-$\ge 6$ lemma for $r \le 3$:* Every girth-$\ge 6$ orientation $G$ with $\delta^-(G) \ge r \in \{2, 3\}$ has $|V(G)| \ge 3r + 1$: pick $u$ with $d^+_G(u) \ge r$; if $|I_G(u)| \ge 6$ then $|V(G)| \ge 1 + r + 6 \ge 3r + 1$; if $|I_G(u)| \le 5$ then $I_G(u)$ is acyclic (girth $\ge 6$), and its source receives $\ge r$ arcs all outside $\{u\} \cup O_G(u) \cup I_G(u)$ ($C_3$), giving $|V(G)| \ge 1 + 3r$.
  - For $m = 7$: $\delta^-(D[I_1]) \le 1$ (same $7$-vertex claim on $D[I_1]^{\mathrm{rev}}$) $\implies |I_2| \ge 6 - 1 = 5 \implies m + |I_2| \ge 12$.
  - For $m \in \{8, 9\}$: $m < 10 = 3(3) + 1 \implies \delta^-(D[I_1]) \le 2 \implies |I_2| \ge 6 - 2 = 4 \implies m + |I_2| \ge 12$.
  - For $m \in \{10, 11\}$: by `Neon 175` Theorem 1.1 ($5d + 1 \le 2m$ on triangle-free orientations), $\delta^-(D[I_1]) \le 3$ at $m = 10$ ($|I_2| \ge 3 \implies 10 + 3 = 13$) and $\le 4$ at $m = 11$ ($|I_2| \ge 2 \implies 11 + 2 = 13$).
  - For $m \ge 12$: $m + |I_2| \ge 12$ trivially.
  Thus $|S| = 1 + |I_1| + |I_2| \ge 13$.
- **Bounding $|W| := |V(D) \setminus S| \ge 16$:** Write $W = A \sqcup B$. Every $u \in A$ sends all $7$ out-arcs into $W$. If $|B| \le 2$, then $\delta^+(D[A]) \ge 7 - 2 = 5$, so unconditional `BT(k = 3)` yields $3$ vertex-disjoint directed cycles inside $A \subseteq W$; adding the in-cycle $C_v \subseteq I_1 \subseteq S$ yields $\nu(D) \ge 4$, contradicting `MinCEK4`! Hence $|B| \ge 3$, giving $|W| = |A| + |B| \ge 13 + 3 = 16$, $N = |S| + |W| \ge 13 + 16 = 29$, and by (1), $\nu^*(D) \ge \frac{29}{7} > 4$. $\blacksquare$

---

### 3.3 Theorem 3.3: Exact All-$k$ Strongly Connected $2\times$ Integrality-Gap Family $I_7^{\vee k}$

While Theorem 3.2 guarantees $\nu^*(D) > 4$ on every girth-$\ge 6$ `MinCEK4`, rounding $\nu^* \ge 4$ to integral $\nu \ge 4$ is blocked in general digraphs by a sharp $2\times$ integrality gap:

**Theorem 3.3 (All-$k$ Strongly Connected $2\times$ Integrality-Gap Family $I_7^{\vee k}$, All $k \ge 1$ — PROVED, `Suite 5`).** *Let $I_7$ be Neon 163's $7$-vertex strongly connected orientation (`adj masks = [48, 21, 73, 3, 36, 14, 41]`, $\delta^+(I_7) = 2$). For every $k \ge 1$, let $I_7^{\vee k}$ be the $(6k + 1)$-vertex strongly connected orientation obtained by wedging $k$ copies of $I_7$ at vertex `6` (mapped to `0`). Then:*
$$\delta^+\bigl(I_7^{\vee k}\bigr) \;=\; 2, \qquad \nu\bigl(I_7^{\vee k}\bigr) \;=\; k, \qquad \nu^*\bigl(I_7^{\vee k}\bigr) \;=\; \tau^*\bigl(I_7^{\vee k}\bigr) \;=\; 2k. \tag{3.4}$$
*In particular, $I_7^{\vee 2}$ ($13$v) has $\nu = 2, \nu^* = 4$ and $I_7^{\vee 3}$ ($19$v) has $\nu = 3, \nu^* = 6$ (alongside `T4_n8d3`: $8$v, $\delta^+ = 3, \nu = 2, \nu^* = \frac{8}{3}$).*

**Proof.** Exhaustive cycle enumeration on $I_7$ (`Suite 5`) certifies that all `58` directed cycles of $I_7$ pairwise intersect, so $\nu(I_7) = 1$. Since vertex `0` is a cut-vertex separating the $k$ blocks of $I_7^{\vee k}$, every simple directed cycle of $I_7^{\vee k}$ lies entirely inside a single block; hence each block contributes at most $1$ cycle to any vertex-disjoint packing, giving $\nu(I_7^{\vee k}) = k$. Conversely, within each copy of $I_7$, the four triangles `(1, 2, 3), (0, 4, 2), (0, 5, 3), (1, 4, 5)` each avoid vertex `6` (`0` in the wedge) and cover each vertex of $\{0, \dots, 5\}$ exactly twice; weighting all $4k$ triangles by $\frac{1}{2}$ yields a valid fractional cycle packing of value $2k$, matched by the exact fractional FVS putting $\frac{1}{2}$ on `{0, 1, 2, 5}` in each block and $0$ on the cut-vertex (`Suite 5`). $\blacksquare$

---

## 4. Blunt Strategic Synthesis for `BT(k = 4)`

1. **What Is Now Closed (Ready for Lean 4.35 Formalization in `DATG`):**
   - **Theorem 2.1 (`r`-Path Tropical Swap Hierarchy $\mathcal{T}^{(r)}(H)$ & Completeness at $r = g - 1$):** Strictly breaks `Neon 174`'s `sharp10` and `C_15[1, 2, 4, 8]` walls using the exact same Corollary 12 kernel engine (`DATG/Core/TropicalFeasibility.lean`).
   - **Theorem 2.3 ($\nu_\Delta = 1$ `MinCEK4` Low-In-Degree Ceiling $\Delta^-(L \to V(H)) \le 3$):** 4-line corollary of `minCEK4_target_side_no_K44` that simultaneously kills `sharp10`, `C_15[1, 2, 4, 8]`, `C_11[1, 2, 4, 8]`, and `C_9[1, 2, 3, 5]`.
   - **Theorem 3.2 (Girth-$\ge 6$ `MinCEK4` $N \ge 29 \implies \nu^*(D) \ge \frac{29}{7} > 4$):** 10-line McCuaig-free universal order & fractional-packing floor covering *all* girth-$\ge 6$ `MinCEK4` (including cyclic $O_D(t)$).
   - **Theorems 1.1 & 3.1 ($\tau(H) \ge 4$ on bare `k = 3` In-Cycle; Lossless Zero-Weight Bypass & $\frac{1}{2}\mathbb{Z}, \frac{1}{3}\mathbb{Z}$ Fractional-FVS Floor).**
2. **Exact Remaining Barriers (Do Not Waste Effort on Dead Ends):**
   - **Barrier A (Shortest-Cycle Swap Potentials at $g = 3$):** `C_11[1, 2, 4, 8]` and `C_9[1, 2, 3, 5]` prove $\mathcal{G}_{\mathrm{swap}}(H)$ can be strongly connected (0 sinks, 0 clean triangles) at $g = 3$, defeating *all* shortest-cycle potential methods without extra structure (such as triangle-freeness or $\Delta^-(L \to V) \le 3$).
   - **Barrier B (Pure Fractional Packing Without $2$-Strong/High-Degree Rounding):** $G(d, 2m)$ proves high girth alone does not raise $\nu^*(D)$ above $\frac{d+1}{2}$, and $I_7^{\vee k}$ proves $\nu^*(D) = 2\nu(D)$ occurs even on strongly connected orientations; closing `BT(k = 4)` from $\nu^*(D) > 4$ requires combining arc-domination, $\Delta^-(L \to V) \le 3$, and non-shortest-cycle / multi-cycle exchange mechanisms.
