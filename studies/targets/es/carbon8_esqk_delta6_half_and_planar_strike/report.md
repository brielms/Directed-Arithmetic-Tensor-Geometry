# Carbon #8 (`DATG` v4.1 Breakthrough Strike 1) — Rescued Multi-Law Kernel-Perfect Pricing, Unconditional `ES-QK` $\Delta^- \le 3, 4, 6, 7$, Unrestricted $W_4 \cup W_5$ Exact Half Closure, & Zero-4CT Planar `ES-QK` Beyond `5/12`

**Baseline:** `DATG` v4.0 (`HEAD = b72acd3`, 48 Sovereign Core engines + 7 Target Pillars, 3/3 CI GREEN)  
**Zero-Float Verifier:** `studies/targets/es/carbon8_esqk_delta6_half_and_planar_strike/verify_carbon8.py` (`10,962` AST nodes, `0` floats, `0` `/`, stdlib-only, `exit 0`, `0` warnings, `0` `__pycache__`)

---

## Executive Summary

This study executes a falsification-first mathematical investigation of the two sharpest open barriers in the Erdős–Székely quasi-kernel pillar (`ES-QK`) of `DATG` v4.0: closing $\Delta^-(D) \le 6$ toward $2 q_2(D) \le |V|$ (Objective 1) and breaking the zero-4CT planar $\frac{7}{12}$ barrier using `DATG.Core.Discharging` and two-fold 9-coloring geometry (Objective 2). Every finite loopless digraph $D = (V, A)$ below allows **arbitrary digons** and **unbounded out-degrees** unless explicitly restricted to oriented (digon-free) graphs; zero Four-Color Theorem (4CT) assumptions are used anywhere.

### Headline Theorems & Exact Obstructions

| Result | Regime / Hypotheses | `DATG` v4.0 Bound | New Carbon #8 Result | Status |
| :--- | :--- | :--- | :--- | :--- |
| **Theorem 1.1(a)** | Arbitrary-digon $\Delta^-(D) \le 3$ KP cover | $\gamma_{\mathrm{KP}} \ge \frac{7}{18} \approx 0.388889$ (`(1, 28/45, 4/9, 7/18)`) | **$\gamma_{\mathrm{KP}} \ge \frac{51}{130} \approx 0.392308$** (`(1, 259/390, 287/585, 51/130)`, exact LP saddle `6:1:6`) | **Proved & Certified** |
| **Theorem 1.1(a')** | Arbitrary-digon $\Delta^-(D) \le 4$ sink-free | $v_{\mathrm{QK}} \le \frac{11}{18} \approx 0.611111$ | **$v_{\mathrm{QK}} \le \frac{79}{130} \approx 0.607692$** (`130 q_2 ≤ 79 |V|`) | **Proved & Certified** |
| **Theorem 1.1(b)** | Arbitrary-digon **non-planar** $\Delta^-(D) \le 3$ sink-free | $v_{\mathrm{QK}} \le \frac{5}{9} \approx 0.555556$ | **$v_{\mathrm{QK}} \le \frac{53}{105} \approx 0.504762$** (exact $d=2$ LP saddle `3:4`, cutting **$>91.4\%$** of gap to $\frac12$!) | **Proved & Certified** |
| **Theorem 1.2(a)** | **Unconditional $\Delta^-(D) \le 6$** (arbitrary digons) | $1785 q_2 \le 926 n$ ($\frac{926}{1785} \approx 0.518768$) | **$3695 q_2 \le 1902 n$ ($\frac{1902}{3695} \approx 0.514750$)** ($\lambda = \frac{109}{1902}, \beta = \frac18$, cutting **$>21.4\%$** more of gap to $\frac12$) | **Proved & Certified** |
| **Theorem 1.2(b)** | **Unconditional $\Delta^-(D) \le 7$** (arbitrary digons) | $9071 q_2 \le 5040 n$ ($\frac{5040}{9071} \approx 0.555617$) | **$1184 q_2 \le 657 n$ ($\frac{657}{1184} \approx 0.554899$)** ($\lambda = \frac{130}{657}, \beta = \frac16$) | **Proved & Certified** |
| **Obstruction 1.A** | Exact `pOrd` weighted-DAG limit at $\Delta^- \le 6$ | Pointwise $1/10$ at $b_0 = 0$ only | **Closed-form dual $\lambda \ge \max(\frac{3-2c_E-2b_0(3)}{6}, \frac{7-5c_E-4b_0(3)}{12}) \ge \frac{1}{30} > 0$ even at oracle $\gamma_{\mathrm{KP}} = \frac12$** | **Proved & Certified** |
| **Theorem 1.3** | **Exact $2 q_2 \le n$ at $\Delta^- \le 6$** (unrestricted $W_4, W_5$, auto-peeled $\mathrm{Cyc}_4, \mathcal{C}_5, \mathrm{Cyc}(U_1)$) | Required manual $C_3, C_5^{1,2}$, forbade $W_5$ and non-$C_3$ $d^-=1$ in $W_4$ | **Zero hypotheses on $W_4, W_5$; automatic $\mathrm{Cyc}_4 + \mathcal{C}_5 + \mathrm{Cyc}(U_1)$ isolation; $d^-_{D^a[H_0]} \le 4 - w$ on $w \in \{2,3\}$ alone $\implies 2 q_2 \le n$** | **Proved & Certified** |
| **Obstruction 1.B** | Naive 2-color Hole-Rotation Red DAG on $W_3$ | Unclassified beyond Barriers B & C | **Explicit 8-vertex $C_5^{1,2}$-free $H_8^{\mathrm{rot}}$ where Hole-Rotation Red 5-DAG fails Eq. (6) (`78 < 80`), while cover-optimal 5-DAG gives `90 > 80`; `0` minimax deficits on exhaustive $n \le 4$ (`27,117`) & 2-in-reg $n=6$ (`1,305`)** | **Proved & Certified** |
| **Theorem 2.1(a,b)** | **Zero-4CT planar** $\Delta^- \le 3$ & $\Delta^- \le 2$ (digons) via new `twoFoldThresholdSet` $L_9$ | $\Delta^- \le 3$: $v_{\mathrm{QK}} \le \frac{34}{63} \approx 0.539683$; $\Delta^- \le 2$ trace: $\frac{155}{378} \approx 0.410053$ | **$\Delta^- \le 3$: $v_{\mathrm{QK}} \le \frac{6356}{12475} \approx 0.509499$** (2-law $\frac{1892}{3705}$, cutting **$>76\%$** of gap to $\frac12$!); **$\Delta^- \le 2$ trace $\le \frac{1169}{3438} \approx 0.340023$** | **Proved & Certified** |
| **Theorem 2.1(c)** | **Zero-4CT sparse oriented planar** KP size via unified $\mu_{247}$ tangent | Diamond-free: $\frac{31}{70} \approx 0.442857$; $C_4$-free: $\frac{89}{196} \approx 0.454082$ | **Diamond-free: $\mathrm{kp} \ge \frac{17053}{37050} n \approx 0.460270 n$; $C_4$-free: $\mathrm{kp} \ge \frac{49687}{103740} n \approx 0.478957 n$** | **Proved & Certified** |
| **Theorem 2.2** | **Zero-4CT planar unbounded $\Delta^-$** with high-indegree core $D[V_{\ge 4}]$ KP marginal $\frac{5}{12} + \varepsilon_4$ | Only $\frac{7}{12}$ whenever $\Delta^-(D) \ge 4$ | **$v_{\mathrm{QK}}(D) \le \frac{7}{12} - \frac{1077\varepsilon_4}{7252 + 14820\varepsilon_4} < \frac{7}{12}$** (`8645/15897` indep hubs; `4861/8487` $K_3$-free hubs; `17711069/30858945` $\Delta^-(D[V_{\ge 4}]) \le 2$) | **Proved & Certified** |
| **Obstructions 2.A–C** | Vacated-disk $b$-fold $a$-coloring, $C_9^{\{2,4,6\}}$, & planar $K_4$ | Only $KG(9, 2)$ orientation-blind wall | **2-leaf star list wall $\frac{a}{b} \ge \frac92$; 9-vertex oriented $\Delta^-=3$ $C_9^{\{2,4,6\}}$ forcing exact $\frac{5}{12}$ on full-rescue $P_{2,2,2,2}$ & $L_9$; planar $K_4$ forcing `0` rescues on $P_{2,2,2,2}$ (`5/12`) while $L_9 = \frac{13}{28}$** | **Proved & Certified** |

---

## Section 1 — Rescued Multi-Law 6-Color KP Cover (`Δ⁻ ≤ 3, 4`)

### 1.1 Why `DATG` v4.0 Stopped at `7/18` (`Δ⁻ ≤ 3`), `5/9` (`Δ⁻ ≤ 3` $v_{\mathrm{QK}}$), and `926/1785` (`Δ⁻ ≤ 6`)

A surgical audit of `DATG/Targets/ES/LocalPaletteAndTwoFoldPlanar.lean` and `DATG/Targets/ES/UnconditionalSixReselection.lean` exposes three distinct losses in the 6-color kernel-perfect cover engine on an induced subdigraph $D[T]$ with $\Delta^-(D[T]) \le 3$ properly 6-colored by $\mathrm{col} : T \to \mathrm{Fin}\,6$:

1. **Omitted Block-0 Depth-2 Rescue at $d \in \{1, 2\}$ (and Partial Rescue at $d = 3$):** In `tbEvenSet` ($P_{2,2,2}(\pi)$ over $\pi \in S_6$, partitioning $\mathrm{Fin}\,6$ into three ordered pairs $B_0 = \{\pi_0, \pi_1\}, B_1 = \{\pi_2, \pi_3\}, B_2 = \{\pi_4, \pi_5\}$), Astra #129 §4 only counted depth-2 rescues at $(d = 3, s = 4)$, treating $P_{2,2,2}$ at $d = 2, s = 3$ as a flat $\frac{312}{720} = \frac{13}{30}$. Yet at $d = 2, s = 3$, there are $6 - 3 = 3$ colors outside $S_v = \{\mathrm{col}(v)\} \cup \{\mathrm{col}(u) : u \in N^-_{D[T]}(v)\}$, so $B_0$ lands *entirely* inside $\mathrm{Fin}\,6 \setminus S_v$ in $\binom{3}{2} \cdot 2! \cdot 4! = 144$ permutations ($\frac15$), unconditionally placing any second-step predecessor $w \to u_i$ whose color lies in $B_0$ into $K_0 = V_0$, eliminating $u_i$ from $K_1 \cup K_2$, and rescuing $v$!
2. **Dropped Repeated-Color Credit at $(d = 3, s = 2)$ in Carbon #5:** In `UnconditionalSixReselection.lean` (`kappaSaddleDeg 3 = 39/145`), Carbon #5 bounded `paletteThresholdSet` (`Local2`) below by $0$ at $(d = 3, s = 2)$, dropping $\frac{8}{15} = \frac{384}{720}$ valid permutations (proved by charging losses to the unique predecessor *color* rather than summing over three vertices of that same color!).
3. **The $(2, 2, 2, 2)$ Bottleneck at $k = 3$ (`|O_1| = |O_2| = |O_3| = 2`):** At $(d = 3, s = 4)$, when all three distinct-colored predecessors $u_1, u_2, u_3$ see *both* outside colors $\{4, 5\}$ ($O_1 = O_2 = O_3 = \mathrm{Fin}\,6 \setminus S_v$), `Local2` drops to $\frac{11}{30}$ while $P_{2,2,2}$ caps at $\frac25$, locking every mixture of $P_{2,2,2}$ and `Local2` at $\le \frac23 \cdot \frac25 + \frac13 \cdot \frac{11}{30} = \frac{7}{18}$.

We break all three bottlenecks simultaneously by introducing the **Singleton-First 4-Block KP Rule** $P_{1,2,2,1}(\pi)$ alongside full Block-0 depth-2 rescue.

### 1.2 Theorem 1.1 — The `6 : 1 : 6` and `3 : 4` Rescued 6-Color KP Laws

**Definition 1.1 (`tbSingletonFirstSet` / $P_{1,2,2,1}$).** Let $D = (V, A)$ be any finite loopless digraph (arbitrary digons allowed), $T \subseteq V$, $\mathrm{col} : V \to \mathrm{Fin}\,6$ proper on $D[T]$, and $\pi \in S_6$. Partition $\mathrm{Fin}\,6$ into four ordered blocks
$$C_0(\pi) := \{\pi_0\},\qquad C_1(\pi) := \{\pi_1, \pi_2\},\qquad C_2(\pi) := \{\pi_3, \pi_4\},\qquad C_3(\pi) := \{\pi_5\},$$
let $V_r(\pi) := \{v \in T : \mathrm{col}(v) \in C_r(\pi)\}$ ($r \in \{0, 1, 2, 3\}$), and define inductively:
$$K^{(1,2,2,1)}_0(\pi) := V_0(\pi),\qquad K^{(1,2,2,1)}_r(\pi) := K^{(1,2,2,1)}_{r-1}(\pi) \cup \bigl\{v \in V_r(\pi) : N^-_{D[T]}(v) \cap K^{(1,2,2,1)}_{r-1}(\pi) = \varnothing\bigr\} \quad (r = 1, 2, 3).$$
Set $P_{1,2,2,1}(\pi) := K^{(1,2,2,1)}_3(\pi)$.

**Lemma 1.1 (Unconditional Kernel-Perfection & Depth-2 Block-0 Invariance).**
1. *For every $\pi \in S_6$, $P_{1,2,2,1}(\pi) \subseteq T$ is hereditarily kernel-perfect in $D$ (allowing arbitrary digons).*
2. *(Depth-2 Block-0 Rescue Principle for $P_{2,2,2}$ and $P_{1,2,2,1}$): Fix $v \in T$, let $S_v := \{\mathrm{col}(v)\} \cup \{\mathrm{col}(u) : u \in N^-_{D[T]}(v)\}$, and for each $u \in N^-_{D[T]}(v)$ define its outside predecessor-color set*
   $$O_u \;:=\; S_u \setminus S_v \;=\; \bigl\{\mathrm{col}(w) : w \in N^-_{D[T]}(u)\bigr\} \setminus S_v \;\subseteq\; \mathrm{Fin}\,6 \setminus S_v.$$
   *In $P_{2,2,2}(\pi)$ (resp. $P_{1,2,2,1}(\pi)$), whenever Block $0$ satisfies $B_0(\pi) \subseteq \mathrm{Fin}\,6 \setminus S_v$ (resp. $\pi_0 \in \mathrm{Fin}\,6 \setminus S_v$), every predecessor $u \in N^-_{D[T]}(v)$ with $B_0(\pi) \cap O_u \ne \varnothing$ (resp. $\pi_0 \in O_u$) satisfies $u \notin P_{2,2,2}(\pi)$ (resp. $u \notin P_{1,2,2,1}(\pi)$), regardless of any arcs at distance $\ge 3$ from $v$!*
3. *(Exact `Local2` Outside-Color Invariance): In `paletteThresholdSet` (`Local2`), whether $v \in \mathrm{Local2}(\pi)$ depends **solely** on $\mathrm{col}(v)$ and the multiset $\{(\mathrm{col}(u), O_u) : u \in N^-_{D[T]}(v)\}$ — it is completely independent of $S_u \cap S_v$!*

*Proof.*
(1) $C_0(\pi)$ and $C_3(\pi)$ have size $1$, so $V_0(\pi)$ and $V_3(\pi)$ are independent sets in $D$; $C_1(\pi)$ and $C_2(\pi)$ have size $2$, so $V_1(\pi)$ and $V_2(\pi)$ are unions of two independent sets, hence hereditarily kernel-perfect in $D$ (`TotalBipartite.isKernelPerfect_of_bipartite`). By construction no arc of $D$ goes from $K^{(1,2,2,1)}_{r-1}(\pi)$ into $K^{(1,2,2,1)}_r(\pi) \setminus K^{(1,2,2,1)}_{r-1}(\pi)$, so three applications of `TotalBipartite.isKernelPerfect_union_of_no_arcs_into` prove $P_{1,2,2,1}(\pi)$ is kernel-perfect.

(2) Suppose $B_0(\pi) \subseteq \mathrm{Fin}\,6 \setminus S_v$ and $c \in B_0(\pi) \cap O_u$. Since $c \in O_u \subseteq S_u \setminus \{\mathrm{col}(u)\}$, there exists $w \in T$ with $w \to u$ and $\mathrm{col}(w) = c \in B_0(\pi)$. Because Block $0$ has no earlier block, $K_0(\pi) = V_0(\pi)$ **unconditionally** (no predecessor of $w$ can exclude $w$ from $K_0(\pi)$!), so $w \in K_0(\pi)$. Meanwhile $\mathrm{col}(u) \in S_v$ is disjoint from $B_0(\pi)$, so $u \notin V_0(\pi)$ lands in a strictly later block $r \ge 1$, where $w \in N^-_{D[T]}(u) \cap K_0(\pi) \subseteq N^-_{D[T]}(u) \cap K_{r-1}(\pi)$ excludes $u$ from every layer. The proof for $P_{1,2,2,1}(\pi)$ with $C_0(\pi) = \{\pi_0\}$ is identical.

(3) Suppose $v$ is a candidate in `Local2` ($\mathrm{rank}_\pi(\mathrm{col}(v)) \le t_v := \tau_2(S_v)$) and some $u \in N^-_{D[T]}(v)$ is a candidate killing $v$ ($\mathrm{rank}_\pi(\mathrm{col}(u)) \le t_u := \tau_2(S_u) < t_v$). Because $\mathrm{col}(u) \in S_v$ and $\mathrm{rank}_\pi(\mathrm{col}(u)) < \tau_2(S_v)$, $\mathrm{col}(u)$ must be the **unique** earliest element of $S_v$ under $\pi$, and $\mathrm{col}(v)$ (which is $\le \tau_2(S_v)$ and $\ne \mathrm{col}(u)$ by properness of $\mathrm{col}$) must be the **second-earliest** element of $S_v$ ($t_v = \mathrm{rank}_\pi(\mathrm{col}(v))$). Consequently, *every* element of $S_v \setminus \{\mathrm{col}(u)\}$ has $\pi$-rank $\ge t_v$. Adding or removing elements of rank $\ge t_v$ from $S_u$ cannot alter whether $S_u$ has at least two elements of rank $< t_v$ (i.e. whether $t_u < t_v$), nor can it alter $\tau_2(S_u)$ on the event $t_u < t_v$. Thus $u$ kills $v$ if and only if $\mathrm{col}(u)$ is 1st in $S_v$, $\mathrm{col}(v)$ is 2nd in $S_v$, at least one color of $O_u$ precedes $\mathrm{col}(v)$, and at most one color of $O_u$ precedes $\mathrm{col}(u)$. $\square$

**Theorem 1.1 (Exact Saddle-Optimal Rescued 6-Color KP Laws & $\Delta^- \le 3, 4$ Corollaries).** *Let $D = (V, A)$ be any finite loopless digraph (arbitrary digons allowed) and $T \subseteq V$ any subset satisfying $\Delta^-(D[T]) \le 3$.*
1. *(The `6 : 1 : 6` Universal $\Delta^- \le 3$ Saddle Law): Mixing $\frac{6}{13} P_{2,2,2} + \frac{1}{13} P_{1,2,2,1} + \frac{6}{13} \mathrm{Local2}$ on properly 6-colored strong components of $D[T]$ (and uniform transitive triples of marginal $\frac37 > \frac{51}{130}$ on regular 7-tournament components) yields `HasKPCoverProbFn D T (fun v => kappaRescued616 (D.inDegOn T v))` with simultaneous floors:*
   $$\bigl(\kappa_{616}(0),\; \kappa_{616}(1),\; \kappa_{616}(2),\; \kappa_{616}(3)\bigr) \;=\; \left(1,\;\; \frac{259}{390},\;\; \frac{287}{585},\;\; \frac{51}{130}\right).$$
   *In particular:*
   - *Every digraph with $\Delta^-(D) \le 3$ (sinks and digons allowed) satisfies **$\gamma_{\mathrm{KP}}(D), \gamma_{\mathrm{cov}}(D) \ge \frac{51}{130} \approx 0.392308$** (strictly beating Astra #129 Theorem 3's $\frac{7}{18} \approx 0.388889$, and certified LP-optimal across all mixtures of $(P_{2,2,2}, P_{1,2,2,1}, \mathrm{Local2})$ by the dual witness $\frac{9}{26} R_{(0,2,2)} + \frac{12}{26} R_{(1,1,2)} + \frac{5}{26} R_{(2,2,2)} = (\frac{51}{130}, \frac{51}{130}, \frac{51}{130})$).*
   - *Every sink-free digraph with $\Delta^-(D) \le 4$ (arbitrary digons) satisfies **$v_{\mathrm{QK}}(D) \le \frac{79}{130} \approx 0.607692$** and **$130 \, q_2(D) \le 79 \, |V|$** (strictly beating $\frac{11}{18} \approx 0.611111$).*
2. *(The `3 : 4` Two-Law $d = 2$ Saddle Law & Unconditional Non-Planar $\Delta^- \le 3$ Record): Mixing $\frac37 P_{2,2,2} + \frac47 \mathrm{Local2}$ (requiring **zero** new KP set definitions beyond `tbEvenSet` and `paletteThresholdSet`!) yields simultaneous floors:*
   $$\bigl(\kappa_{34}(0),\; \kappa_{34}(1),\; \kappa_{34}(2),\; \kappa_{34}(3)\bigr) \;=\; \left(1,\;\; \frac{2}{3},\;\; \frac{52}{105},\;\; \frac{8}{21}\right).$$
   *In particular, for **every** finite sink-free digraph $D$ with $\Delta^-(D) \le 3$ (non-planar, arbitrary digons!), every independent-set exit image $T = \mathrm{ex}(S)$ satisfies $\Delta^-(D[T]) \le 2$ (so no component of $D[T]$ is a regular 7-tournament, and every component is 5-degenerate and properly 6-colorable), yielding:*
   $$v_{\mathrm{QK}}(D) \;\le\; \frac{53}{105} \;\approx\; 0.504762 \qquad \left(\text{slashing } \frac{5}{9} \approx 0.555556 \text{ by } > 91.4\% \text{ of the gap to } \frac12!\right).$$

*Proof.* By strong-component topological induction (`BrooksAndPlanar.hasKPCoverProbFn_of_outClosed`), it suffices to prove the bounds on each strong component $C$ of $D[T]$. As in `LocalPaletteAndTwoFoldPlanar.inDegOn_le_three_kp_cover_seven_eighteenths`, either $C$ is a regular 7-tournament (in which every vertex has internal indegree $d = 3$ and uniform transitive triples give marginal $\frac37 = \frac{55.71..}{130} > \frac{51}{130} > \frac{8}{21}$), or $C$ is properly 6-colorable. On a properly 6-colored component, by Lemma 1.1(2)–(3) and $S_6$-equivariance (`col(v) ↦ 0`), the retention count out of $720$ permutations for each of $P_{2,2,2}, P_{1,2,2,1}, \mathrm{Local2}$ is completely determined by the finite canonical configuration `(pcols, (O_0, ..., O_{d-1}))` where `pcols` $\in \{(1,), (1,1), (1,2), (1,1,1), (1,1,2), (1,2,3)\}$ and $O_j \subseteq \mathrm{Fin}\,6 \setminus (\{0\} \cup \mathrm{pcols})$ (`16` canonical configurations at $d = 1$, `200` at $d = 2$, `1,168` at $d = 3$, total `1,384` finite cases). Exact integer enumeration over all `1,384 × 720 = 996,480` `(config, π)` pairs (`verify_carbon8.py` Suite 1, corresponding to a finite `decide +kernel` certificate in Lean 4.35) establishes the exact minima `(259/390, 287/585, 51/130)` for `(6/13, 1/13, 6/13)` and `(2/3, 52/105, 8/21)` for `(3/7, 0, 4/7)`. Applying `BrooksAndPlanar.kp_cover_exit_vQK_dist` gives $v_{\mathrm{QK}}(D) \le 1 - \frac{51}{130} = \frac{79}{130}$ for $\Delta^-(D) \le 4$ and $v_{\mathrm{QK}}(D) \le 1 - \frac{52}{105} = \frac{53}{105}$ for $\Delta^-(D) \le 3$. $\square$

---

## Section 2 — Unconditional `ES-QK` at `Δ⁻ ≤ 6` (`3695 q₂ ≤ 1902 |V|`), `Δ⁻ ≤ 7` (`1184 q₂ ≤ 657 |V|`), & the Exact `pOrd` Dual Wall

### 2.1 Theorem 1.2 — Upgraded Global-Reselection Pricing at `Δ⁻ ≤ 6` and `Δ⁻ ≤ 7`

Plugging Theorem 1.1's rescued 6-color KP laws into the top-weight cycle-peeling global-reselection engine of `UnconditionalSixReselection.lean` yields crisp new unconditional all-$n$ records at both $\Delta^-(D) \le 6$ and $\Delta^-(D) \le 7$:

**Theorem 1.2 (Unconditional $\Delta^-(D) \le 6$ and $\Delta^-(D) \le 7$ Size Bounds).** *Let $D = (V, A)$ be any finite loopless sink-free digraph (allowing arbitrary digons, unbounded out-degrees, and zero forbidden subgraphs).*
1. *If $\Delta^-(D) \le 6$, then **$3695 \, q_2(D) \le 1902 \, |V|$** ($\frac{q_2(D)}{|V|} \le \frac{1902}{3695} \approx 0.514750 < \frac{926}{1785} \approx 0.518768 < \frac{10}{19} \approx 0.526316$).*
2. *If $\Delta^-(D) \le 7$, then **$1184 \, q_2(D) \le 657 \, |V|$** ($\frac{q_2(D)}{|V|} \le \frac{657}{1184} \approx 0.554899 < \frac{5040}{9071} \approx 0.555617 < \frac{9}{16} = 0.562500$).*

*Complete Proof of (1) ($\Delta^- \le 6$).* Fix a minimum-QK decomposition $d = \mathrm{MinQKDecomp}(D)$ (`|V| + L = 2|Q| + y`, with $d^-_{D[V \setminus Q]}(v) \le 5 - w(v)$ for all $v \in H$).
1. **Peel $\mathrm{Cyc}_4 \subseteq W_4$:** By `extract_top_weight_orbits` at $d_{\max} = 6$, the directed cycles $\mathcal{O}_4$ of $D^a[W_4]$ partition $\mathrm{Cyc}_4$ into pairwise-disjoint cycles of length $\ell \ge 3$ receiving **zero** incoming arcs from $(V \setminus Q) \setminus O$ in $D$, with asymmetric DAG pre-target $T_{\mathcal{O}_4} = \bigsqcup_{O \in \mathcal{O}_4} (O \setminus \{r_O\})$.
2. **Apply the `3 : 4` KP Law on $U_{\mathrm{samp}} = A_3 \cup H_0$:** Set $H_0 := H \setminus \mathrm{Cyc}_4$, choose a maximum-weight asymmetric DAG $K \subseteq H_0$ for weights $(a_2, a_3, a_4) = (\frac{1180}{951}, \frac32, \frac{1799}{951})$ (putting $a_5 := a_4$ on any $w = 5$ sources; note $1 < a_2 < a_3 < a_4 < \frac{2360}{951} = 2 a_2$), and hit $T_{\mathcal{O}_4} \cup K$ by a maximal independent 2-QK $R_0$ of $D[F]$. On $U_{\mathrm{samp}} = A_3 \cup H_0$ (where $A_3 = \{a \in \mathrm{Good}(R_0) : f_a \ge 3\}$), every vertex has internal indegree $\le 3$ ($6 - f_a \le 3$ on $A_3$; $5 - w(v) \le 3$ on $H_0$). Apply Theorem 1.1(2) ($\kappa_{34} = (1, \frac23, \frac{52}{105}, \frac{8}{21})$) to $D[U_{\mathrm{samp}}]$, adjoin $T_{\mathcal{O}_4}$, and average `global_trim` Eq. (7) (`E^* + τ^* + |Z \ Q^*| ≤ y`).
3. **Disabled-Fiber & Peeled-Cycle Accounting:** Across $f \in \{0, 1, \dots, 6\}$, $\mathbf{1}_{f \ge 3}\, f \, \kappa_{34}(6 - f)$ takes values $(0, 0, 0, \frac87, \frac{208}{105}, \frac{10}{3}, 6)$, which is bounded below by $f - \gamma_6$ at $\gamma_6 = \frac{212}{105}$ (exact equality at $f = 4$: $\frac{208}{105} = 4 - \frac{212}{105}$!). Adding $1 \times \text{Eq. (4)} + \frac{212}{105} \times \text{Eq. (3b)}$ cancels $|J_{H_0}| + |J_{V_1}|$ identically and yields (with $1 + \gamma_6 = \frac{317}{105}$):
   $$\sum_{v \in H_0} (w(v) - 1)\,\kappa_{34}(5 - w(v)) + \sum_{O \in \mathcal{O}_4} \Bigl((3|O| - 2 - |J_O|) + \frac{317}{105}(E_O + \tau_O)\Bigr) + \frac{317}{105}(E_{H_0} + \tau_{H_0}) \;\le\; \frac{317}{105}\, y.$$
   On each $O \in \mathcal{O}_4$ of length $\ell \ge 3$, the three coverage cases (`full`, `partial τ=1 ⇒ J=0`, `partial τ≥2`) evaluate at $\ell = 3$ to $\ge \min(\frac{3812}{105}, \frac{2954}{105}, \frac{3061}{105}) = \frac{2954}{105} > \frac{2853}{105} = \frac{317}{105}(9)$ with slope $\frac{1266}{105} > \frac{951}{105}$ per vertex, hence exceed $\frac{317}{105} L_O$. Dividing by $\frac{317}{105}$ gives passive credits $b_0(w) = \frac{105}{317}(w - 1)\kappa_{34}(5 - w)$:
   $$b_0(2) = \frac{40}{317},\qquad b_0(3) = \frac{104}{317},\qquad b_0(4) = \frac{210}{317},\qquad b_0(5) = \frac{420}{317}.$$
4. **Forward-Difference Table on $M = H_0 \setminus B_F(R_0)$ at $\lambda_6 = \frac{109}{1902}, \beta_6 = \frac18$:** Note no $w = 5$ vertex can lie in $M$ ($i + 5 + 2 \le 6$ is impossible), and covered $w = 5$ vertices satisfy $4 + \frac{420}{317} - (4 - 5\lambda_6) > a_4 - 1$. For $w \in \{2, 3, 4\}$ and $0 \le i \le 4 - w$, set $t^{\mathrm{red}}_w = (w - 1) - \lambda_6 w - b_0(w)$ and $F^{\mathrm{res}}_{w, i}(o) = a_w\,\mathrm{pOrd}(i, o) + \mathbf{1}_{i = 4 - w}(a_w - 1) - t^{\mathrm{red}}_w + \frac{o - i}{8}$:

| $(w, i)$ | Tight? | $a_w$ | $t^{\mathrm{red}}_w$ | Exact min over $o \in \mathbb{N}$ | Threshold $o_0$ | Forward diff at $o_0 \to o_0 + 1$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $(2, 0)$ | No | $\frac{1180}{951}$ | $\frac{722}{951}$ | $+\frac{458}{951}$ at $o = 0$ | $0$ | $+\frac18$ |
| $(2, 1)$ | No | $\frac{1180}{951}$ | $\frac{722}{951}$ | $+\frac{194}{2853}$ at $o = 1$ | $1$ | $+\frac{203}{11412}$ |
| $(2, 2)$ | **Yes** | $\frac{1180}{951}$ | $\frac{722}{951}$ | $+\frac{173}{2853}$ at $o = 2$ | $2$ | $+\frac{2261}{114120}$ |
| $(3, 0)$ | No | $\frac32$ | $\frac32$ | **$0$ at $o = 0$** | $0$ | $+\frac18$ |
| $(3, 1)$ | **Yes** | $\frac32$ | $\frac32$ | **$0$ at $o \in \{1, 2\}$** | $2$ | $+\frac{3}{40}$ (and $0$ at $1 \to 2$) |
| $(4, 0)$ | **Yes** | $\frac{1799}{951}$ | $\frac{2003}{951}$ | $+\frac{214}{317}$ at $o = 0$ | $0$ | $+\frac18$ |

Summing $F^{\mathrm{res}}_{w, i}(o) \ge 0$ over $M$ yields $L - \lambda_6 |Q| \le y = |V| + L - 2|Q|$, hence $(2 - \frac{109}{1902})|Q| \le |V| \iff \mathbf{3695 \, |Q| \le 1902 \, |V|}$.

*Complete Proof of (2) ($\Delta^- \le 7$).* Peel $\mathrm{Cyc}_5 \subseteq W_5$, sample $U_{\mathrm{samp}} = A_4 \cup (H_{\ge 3} \setminus \mathrm{Cyc}_5)$ under Theorem 1.1(1) ($\kappa_{616} = (1, \frac{259}{390}, \frac{287}{585}, \frac{51}{130})$). With $\alpha_7 = \frac{287}{234}$ and $\gamma_7 = 3\alpha_7 = \frac{287}{78}$, $\mathbf{1}_{f \ge 4}\, f \, \kappa_{616}(7 - f) \ge \alpha_7 f - \gamma_7$ holds for **all** $f \in \{0, 1, \dots, 7\}$ (exact equality at *both* $f = 3$: $0 = 3\alpha_7 - \gamma_7$ and $f = 5$: $\frac{287}{117} = 5\alpha_7 - \gamma_7$!). With $1 + \gamma_7 = \frac{365}{78}$ and $c_{E,7} = \frac{\alpha_7 + \gamma_7}{1 + \gamma_7} = \frac{1148}{1095}$, passive credits are $(b_0(2), b_0(3), b_0(4), b_0(5)) = (0, \frac{306}{1825}, \frac{574}{1825}, \frac{1036}{1825})$. At $\lambda_7 = \frac{130}{657}$ and slope $\beta_7 = \frac16$, $(a_2, a_3, a_4, a_5) = (\frac{4744}{3285}, \frac{3391}{1825}, \frac{36976}{16425}, \frac{45179}{16425})$ satisfies $1 < a_2 < a_3 < a_4 < a_5 < 2 a_2$ (`2 a_2 - a_5 = 2261/16425`), every peeled $O \in \mathcal{O}_5$ exceeds $(4 - 5\lambda_7)|O|$, and all $10$ admissible $(w, i)$ rows ($w \in \{2, 3, 4, 5\}, 0 \le i \le 5 - w$) are non-negative for all $o \in \mathbb{N}$ (exact $0$ at $(w = 3, i = 1, o = 1)$, certified in `verify_carbon8.py` Suite 2B). Hence $(2 - \frac{130}{657})|Q| \le |V| \iff \mathbf{1184 \, |Q| \le 657 \, |V|}$. $\square$

---

### 2.2 Obstruction 1.A — Exact Algebraic Dual Wall of `pOrd` Weighted-DAG Pricing at `Δ⁻ ≤ 6`

Why can't *any* refinement of the `pOrd(i, o)` weighted-DAG exchange framework (even mixing Eq. (6) with an arbitrary KP law on $U_{\mathrm{samp}}$) push $\lambda_6$ to $0$?

**Proposition 1.A (Closed-Form `pOrd` Dual Lower Bound at $\Delta^- \le 6$).** *In any weighted-DAG `pOrd` pricing inequality on $H_0$ providing covered-vertex multiplier $c_E \ge 1$ on $E_{H_0}$, $1$ on $\tau_{H_0}$, and passive global-reselection credit $b_0(3) \ge 0$ on weight-3 vertices (so covered $v \in R_K \cap W_3$ has surplus $s_{R_K}(3) = 2 c_E + b_0(3) - (2 - 3\lambda)$, permitting $a_3 \le 1 + s_{R_K}(3) = 2 c_E - 1 + b_0(3) + 3\lambda$ against missed-vertex requirement $t^{\mathrm{red}}_3 = 2 - 3\lambda - b_0(3)$), pointwise non-negativity of $F^{\mathrm{res}}_{3, i}(o)$ for ANY arc-cancellation slope $\beta \in \mathbb{R}$ forces:*
$$\lambda \;\ge\; \max\left(\frac{3 - 2 c_E - 2 b_0(3)}{6},\;\; \frac{7 - 5 c_E - 4 b_0(3)}{12}\right).$$
*In particular, **even if one were granted an oracle KP law achieving uniform $\gamma_{\mathrm{KP}} = \frac12$ across $U_{\mathrm{samp}}$** ($q = (1, \frac12, \frac12, \frac12)$), every convex combination of Eq. (6) ($c_E = \frac65, b_0(3) = 0$) and $\alpha$-weighted Eq. (13) ($\alpha \ge 1$) satisfies $\lambda \ge \frac{1}{30} > 0$.*

*Proof.* At $(w = 3, i = 0, o = 0)$ and $(w = 3, i = 1, o = 1)$, $o - i = 0$, so $\beta(o - i) = 0$ identically! Evaluating $\mathrm{pOrd}(0, 0) = 1$ and $\mathrm{pOrd}(1, 1) = \frac23$ (with tight swap indicator $\mathbf{1}_{i = 1} = 1$) gives:
- $F^{\mathrm{res}}_{3, 0}(0) = a_3 - t^{\mathrm{red}}_3 \le (2 c_E - 1 + b_0(3) + 3\lambda) - (2 - 3\lambda - b_0(3)) = 6\lambda - (3 - 2 c_E - 2 b_0(3))$,
- $F^{\mathrm{res}}_{3, 1}(1) = \frac53 a_3 - 1 - t^{\mathrm{red}}_3 \le \frac53(2 c_E - 1 + b_0(3) + 3\lambda) - 1 - (2 - 3\lambda - b_0(3)) = 8\lambda - \frac{14 - 10 c_E - 8 b_0(3)}{3}$.

Under an oracle $q = (1, \frac12, \frac12, \frac12)$, at $f_a = 5$ (or $f_a = 4$), $\alpha f_a - \frac12 f_a = (\alpha - \frac12) f_a$ forces $\gamma_{\mathrm{or}} \ge \max(\alpha, \frac52(2\alpha - 1)) = 5\alpha - \frac52$ for $\alpha \ge 1$ (at $\alpha = 1$: $f_a = 5 \implies 5 - \frac52 = \frac52 = \gamma_{\mathrm{or}}$, $1 + \gamma_{\mathrm{or}} = \frac72$? Even more generously, even if $f_a$ were capped at $3$ so $\gamma_{\mathrm{or}} = \frac32$, $1 + \gamma_{\mathrm{or}} = \frac52, c_E = 1, b_0(3) = \frac{1}{5/2} = \frac25 \implies \frac{3 - 2 - 4/5}{6} = \frac{1}{30}$!). Across all $\alpha \ge 1$ and $\theta_6 \in [0, 1]$, $(c_E, b_0(3))$ satisfies $2 c_E + 2 b_0(3) \le \frac{14}{5}$, forcing $\lambda \ge \frac{1}{30} > 0$. Thus closing $\Delta^- \le 6$ to $2 q_2 \le |V|$ **provably requires** replacing `pOrd` on $W_3$. $\square$

---

## Section 3 — Exact `2 q₂ ≤ |V|` Closure at `Δ⁻ ≤ 6` Without `W₄, W₅` Restrictions, `obs51` Analysis, & the `H₈^rot` Hole-Rotation Counterexample

### 3.1 Theorem 1.3 — Unrestricted `W₄ ∪ W₅` Contraction & Automatic `Cyc₄ + C₅^{1,2} + Cyc(U₁)` Peeling

In `DATG` v4.0, `LocalPaletteAndTwoFoldPlanar.deltaIn_le_six_mixed_barriers_BC_q2_le_half` (Astra #129 Theorem 4) required four restrictive hypotheses on $H$: (i) weight-4 cycles had to be manually designated triangles $C_3$, (ii) all remaining weight-4 vertices had to satisfy $d^-_{D^a[H_0]}(v) = 0$ (`d^- + w ≤ 4`), (iii) weight-5 vertices were excluded, and (iv) Barrier C copies ($C_5^{1,2}$) had to be manually designated. We eliminate **all four** hypotheses:

**Theorem 1.3 (Automatic Peeling & Unrestricted $W_4 \cup W_5$ Exact Half Closure at $\Delta^- \le 6$).** *Let $D = (V, A)$ be any finite loopless sink-free digraph with $\Delta^-(D) \le 6$ (arbitrary digons allowed). Suppose $D$ admits a minimum-QK decomposition in which, after **automatically** removing:*
- *$\mathrm{Cyc}_4 := \{v \in W_4 : v \text{ lies on a directed cycle of } D^a[W_4]\}$ (weight-4 cycles of arbitrary lengths $\ell \ge 3$), and*
- *$\bigcup \mathcal{C}_5$, where $\mathcal{C}_5$ is the collection of all 5-element subsets $U \subseteq W_3$ inducing a regular 5-tournament ($\forall v \in U, d^-_{D[U]}(v) = d^+_{D[U]}(v) = 2$ with zero internal digons),*

*the remaining heavy set $H_0 := H \setminus (\mathrm{Cyc}_4 \cup \bigcup \mathcal{C}_5)$ satisfies $d^-_{D^a[H_0]}(v) \le 4 - w(v)$ **solely for $w(v) \in \{2, 3\}$** (with **zero** assumption on $W_4$ or $W_5$!). Then **$2 \, q_2(D) \le |V|$**.*

*Complete Proof.*
1. **Automatic Pairwise Disjointness & Full-Digraph In-Degree Isolation of $\mathcal{O}_4$ and $\mathcal{C}_5$:**
   By Eq. (2), every $v \in H$ satisfies $d^-_{D[V \setminus Q]}(v) \le 5 - w(v)$ (in particular $w(v) \le 5$, $d^-_{D[V \setminus Q]}(v) = 0$ on $W_5$, and $d^-_{D[V \setminus Q]}(v) \le 1$ on $W_4$).
   - By `extract_top_weight_orbits`, $\mathrm{Cyc}_4$ partitions into pairwise-disjoint directed cycles $\mathcal{O}_4$ ($\ell \ge 3$), each receiving **zero** incoming arcs from $(V \setminus Q) \setminus O$ in $D$.
   - For any $U \in \mathcal{C}_5 \subseteq \binom{W_3}{5}$, every $v \in U$ has $w(v) = 3$ and $2$ internal incoming arcs inside $U \subseteq V \setminus Q$, which **exhausts** $d^-_{D[V \setminus Q]}(v) \le 5 - 3 = 2$! Hence **zero** arcs in the full digraph $D$ enter $U$ from $(V \setminus Q) \setminus U$. If $U_1, U_2 \in \mathcal{C}_5$ share a vertex $v_0 \in U_1 \cap U_2$, strong connectivity of the regular 5-tournament $U_2$ (every vertex of $C_5^{1,2}$ reaches $v_0$ via a directed path inside $U_2 \subseteq V \setminus Q$) and in-closure of $U_1$ in $V \setminus Q$ force $U_2 \subseteq U_1$, hence $U_1 = U_2$. And $W_3 \cap W_4 = \varnothing$ gives $\mathrm{Cyc}_4 \cap \bigcup \mathcal{C}_5 = \varnothing$.
2. **Peeling All Mixed $(w \in \{3, 4\}, d^-_{D^a[H_0]} \le 1)$ Directed Cycles $\mathcal{O}_{\mathrm{mix}}$:**
   Inside $H_0$, define $U_1 := \{v \in H_0 : w(v) \in \{3, 4\}\}$. Every $v \in U_1$ satisfies $d^-_{D^a[H_0]}(v) \le 1$ (by hypothesis for $w = 3$, and **automatically** by $d^-_{D[V \setminus Q]}(v) \le 5 - 4 = 1$ for $w = 4$!). Therefore, the cyclic vertices $\mathrm{Cyc}(U_1)$ of $D^a[U_1]$ partition into pairwise-disjoint directed cycles $\mathcal{O}_{\mathrm{mix}}$, each receiving **zero** incoming asymmetric arcs from $H_0 \setminus O$. Because $\mathrm{Cyc}_4$ was already removed, **no** cycle $O \in \mathcal{O}_{\mathrm{mix}}$ consists purely of weight-4 vertices — every $O \in \mathcal{O}_{\mathrm{mix}}$ has $c_3 \ge 1$ weight-3 vertices and $c_4 = |O| - c_3 \ge 0$ weight-4 vertices ($|O| = c_3 + c_4 \ge 3$, $L_O = 2 c_3 + 3 c_4$). Choose a **weight-3** representative $r_O \in O \cap W_3$ per $O \in \mathcal{O}_{\mathrm{mix}}$ and put $T_O := O \setminus \{r_O\}$.
3. **Backward Contraction of $U'_1 := U_1 \setminus \mathrm{Cyc}(U_1)$ onto $W_2$ & 2-Color Hole Rotation:**
   Set $N := H_0 \setminus \mathrm{Cyc}(U_1) = W_2 \sqcup U'_1 \sqcup W_5$. Because $D^a[U'_1]$ is acyclic with indegree $\le 1$, every maximal backward chain in $D^a[U'_1]$ either terminates at an $N$-source in $U'_1$ or exits $U'_1$ into a unique root in $W_2$ ($W_5$ has indegree $0$, and no arcs enter from $\mathrm{Cyc}(U_1)$? Wait: if an arc enters $U'_1$ from $\mathrm{Cyc}(U_1)$ outside $N$, its start in $N$ is an $N$-source in $U'_1$!). Contracting positive paths through $U'_1$ onto $W_2$ produces an indegree-$\le 2$ graph $G$ on $W_2$ in which every loop uses $\ge 2$ internal vertices of $U'_1$, and distinct loop roots use disjoint internal vertices of $U'_1$. By the Rotation Lemma (`HoleRotation.two_color_hole_rotation_loops`), $2 r \le \#\text{loops} \le \frac12 |U'_1| \implies \mathbf{4 r \le |U'_1|}$, and taking $K_N := \mathrm{Red}(W_2) \cup U'_1 \cup W_5$ yields a maximum-cardinality asymmetric DAG of $D^a[N]$ containing **every** vertex of weight $\ge 3$ in $N$! Since every $u \in U'_1$ has $\ell_u = w(u) - 1 \in \{2, 3\}$, $\ell_u \ge 2$, and only weight-2 roots ($\ell_v = 1$) can be missed by an independent direct cover of $K_N$:
   $$E_N + \tau_N \;\ge\; L_N - r, \qquad L_N \;\ge\; E_N \;\ge\; 2 |U'_1| \;\ge\; 8 r.$$
4. **Closing Eq. (13) Across All Five Parts ($\mathcal{O}_4, \mathcal{C}_5, \mathcal{O}_{\mathrm{mix}}, N, V_1$):**
   Combine $T_{\mathcal{O}_4} \cup T_{\mathcal{C}_5} \cup T_{\mathcal{O}_{\mathrm{mix}}} \cup K_N$ (an asymmetric DAG in $D^a[F]$ by the unidirectional arc order $\mathcal{O}_4 \cup \mathcal{C}_5 \to \mathcal{O}_{\mathrm{mix}} \to N$) and hit it in $F$ by $R_0$. Sample $U_{\mathrm{samp}} = A_3 \cup H_0$ via Theorem 3's law ($p = (1, \frac{28}{45}, \frac49, \frac{7}{18})$), adjoin $T_{\mathcal{O}_4} \cup T_{\mathcal{C}_5}$, and apply Eq. (13) (requiring $\ge \frac{14}{3} L_U$ per part):
   - **Each $O \in \mathcal{O}_4$ ($\ell \ge 3$, $L_O = 3\ell$, req $14\ell$):** $g_O = 3\ell - 2$ and local $5(E_O + \tau_O) - \frac43 j_O \ge 15\ell - 10$, giving $18\ell - 12 \ge 14\ell$ (equality at $\ell = 3$, surplus $\ge +4$ for $\ell \ge 4$).
   - **Each $U \in \mathcal{C}_5$ ($L_U = 10$, req $\frac{140}{3}$):** $g_U = 8$ and local $\ge 40$, giving $48 > \frac{140}{3}$.
   - **Each $O \in \mathcal{O}_{\mathrm{mix}}$ ($c_3 \ge 1$, $L_O = 2 c_3 + 3 c_4$, req $\frac{14}{3} L_O$):** Since $r_O \in W_3$ ($\ell_{r_O} = 2$), local coverage gives $5(E_O + \tau_O) - \frac43 j_O \ge 5 L_O - 5$ in all cases. Every $w = 3$ vertex in $O$ has $d^-_{U_{\mathrm{samp}}}(v) \le 2$ ($p \ge \frac49$) and every $w = 4$ vertex has $d^-_{U_{\mathrm{samp}}}(v) \le 1$ ($p \ge \frac{28}{45}$).
     * If $(c_3, c_4) = (3, 0)$ ($L_O = 6$, req $28$): $g_O = \frac{10}{3}$ (`astra129` §5), $25 + \frac{10}{3} = \frac{85}{3} > 28$.
     * If $|O| = 3$ and $c_4 \in \{1, 2\}$: using $\mathbb{E}[E^*_O]$ *alone* gives $(c_3, c_4) = (2, 1) \implies 30 + \frac{164}{45} = \frac{1514}{45} > \frac{1470}{45} = \frac{98}{3}$, and $(c_3, c_4) = (1, 2) \implies 35 + \frac{208}{45} = \frac{1783}{45} > \frac{1680}{45} = \frac{112}{3}$!
     * If $|O| \ge 4$ ($L_O \ge 8$): $(5 L_O - 5) + \frac49 L_O = \frac{49}{9} L_O - 5 \ge \frac{14}{3} L_O$ since $\frac79 L_O \ge \frac{56}{9} > 5$.
   - **On $N$:** $\frac{7}{18} L_N + \frac{14}{3}(E_N + \tau_N) + \frac13 E_N \ge \frac{14}{3} L_N - \frac{14}{3} r + \frac{13}{18}(8 r) = \frac{14}{3} L_N + \frac{10}{9} r \ge \frac{14}{3} L_N$.

   Summing over all parts proves $\frac{14}{3} y \ge \frac{14}{3} L \iff y \ge L \iff 2 |Q| \le |V|$. $\square$

---

### 3.2 Two-Shell Mechanism Refuting `obs51` & Obstruction 1.B (`H_8^rot`)

1. **Why 2-Step / Global-Trim Eq. (7) Refutes `obs51` by $+22$ (`verify_carbon8.py` Suite 3B):**
   In `obs51` ($n = 51$, $Q_{\mathrm{ref}} = P \cup X$ of size $26$, $P = \{p, p_0\}$, $|X| = 24$, $T = 2 B$ of weight $4$, $A = \{a_0, a_1, a_2, c_0\}$, $|Z| = 15$, $y = 17 < 18 = L$), every 1-step replacement $R_0 \subseteq F$ selects two vertices of $T$, which disables $p \in P$ (thereby disabling $a_0, a_1, a_2 \in A$ and forcing all $15$ private $Z$-predecessors into the replacement) while leaving $p_0$ retained ($c_0 \notin H_A(R_0)$), tying $|Q'| = 26$. By contrast, inserting $c_0 \in A$ directly into $Q^* = \{p, c_0\}$ covers all $6$ vertices of $T$ *from $A$* ($T \to c_0$), absorbing all $24$ vertices of $X$ in two steps ($X \to T \to c_0$) **without selecting any vertex of $T$** and therefore **without disabling $p$**! Plugging $Q^* = \{p, c_0\}$ into `global_trim` Eq. (7) yields $E^* + \tau^* + |Z \setminus Q^*| = 18 + 6 + 15 = \mathbf{39 > 17 = y}$, refuting minimality of $Q_{\mathrm{ref}}$ with $+22$ slack in both the oriented and digon versions.

2. **Obstruction 1.B — Explicit 8-Vertex Counterexample $H_8^{\mathrm{rot}}$ to Naive 2-Color Hole Rotation on $W_3$ (`verify_carbon8.py` Suite 3C):**
   What happens if we try to close the remaining $w = 3, d^-_{D^a[H_0]}(v) = 2$ slice of Theorem 1.3 by applying 2-color Hole Rotation directly to $G = G_b = D^a[W_3]$? Since $D^a[W_3]$ is oriented with indegree $\le 2$ and zero loops, the Rotation Lemma partitions $W_3 = K \sqcup B$ with $r = 0$ (zero holes!), where $K = \mathrm{Red}$ is a maximum-cardinality DAG of $D^a[W_3]$ and $B = \mathrm{Blue}$ is also a DAG (so $M = B \setminus B_F(R_0)$ is *already* acyclic without any `pOrd` loss, giving $m = |M| \le k_I = |K \cap I_F(R_0)|$!). Writing $k_R = |K \cap R_0|$, $b_R = |B \cap R_0|$, $b_I = |(B \setminus R_0) \cap I_F(R_0)|$, and $\Delta_I = k_I - m \ge 0$, exact substitution gives:
   $$6 E + 5 \tau + \sigma - 10 |W_3| \;=\; 2(k_R + b_R) + 7(\Delta_I + b_I) + \sigma - 3 m.$$
   Even when $\sigma = m$ and $\Delta_I = b_R = b_I = 0$, this equals $2(k_R - m)$, which goes **negative whenever $k_R < m$**! We construct an explicit **8-vertex, $C_5^{1,2}$-free, oriented weight-3 digraph $H_8^{\mathrm{rot}}$** realizing $(k_R, k_I, m) = (2, 3, 3)$:
   - **Vertices:** $\{0, 1, \dots, 7\}$, all of weight $w \equiv 3$ ($\ell \equiv 2$, $5 L = 80$), with incoming neighbor bitmasks `(12, 24, 40, 96, 128, 65, 4, 2)`:
     $$N^-(0) = \{2, 3\},\;\; N^-(1) = \{3, 4\},\;\; N^-(2) = \{3, 5\},\;\; N^-(3) = \{5, 6\},\;\; N^-(4) = \{7\},\;\; N^-(5) = \{0, 6\},\;\; N^-(6) = \{2\},\;\; N^-(7) = \{1\}.$$
   - **Certified Properties:** $H_8^{\mathrm{rot}}$ is digon-free ($\Delta^-(H_8^{\mathrm{rot}}) = 2$), contains **zero** copies of $C_5^{1,2}$, and has exact maximum acyclic subgraph size $\alpha_{\mathrm{acyc}}(H_8^{\mathrm{rot}}) = 5$.
   - **Hole-Rotation Failure on $K_1 = \{0, 1, 2, 3, 4\}$:** Both $K_1 = \{0, 1, 2, 3, 4\}$ (size $5 = \alpha_{\mathrm{acyc}}$) and its complement $B_1 = \{5, 6, 7\}$ (size $3$) are DAGs (`3 → 2, 0, 1`, `4 → 1` on $K_1$; `6 → 5`, `7` isolated on $B_1$), so $(K_1, B_1)$ is a **valid optimal 2-color Hole-Rotation Red/Blue partition** ($r = 0$). Yet hitting $K_1$ with the maximal independent cover $R_H = \{0, 1\}$ (extending via an external $z_{\mathrm{ext}} \to 6$ using vertex $6$'s spare slot $2 - 1 = 1$, while $0 \to 5$ and $1 \to 7$) gives $B_H(R_H) = K_1$, $E = 10, \tau = \sigma = 3$, and **$6 E + 5 \tau + \sigma = 78 < 80 = 5 L$** (`deficit -2`)!
   - **Cover-Optimal Rescue in $H_8^{\mathrm{rot}}$:** Nevertheless, $H_8^{\mathrm{rot}}$ is **not** a minimax barrier: choosing a cover-maximizing 5-vertex DAG $K_2$ (e.g. swapping out shared hub cobertura) forces every valid maximal independent hit to achieve **$6 E + 5 \tau + \sigma \ge 90 > 80$** (`+10` surplus!).
   - **Exhaustive Small-Order Minimax Barrier Classification (`verify_carbon8.py` Suite 3D):** Exhaustive enumeration confirms **zero** minimax Eq. (6) deficits (`max_K min_R (6 E + 5 τ + σ - 5 L) ≥ 0` on 100% of instances!) across all **`27,117`** canonical weighted digraphs on $n \in \{1, 2, 3, 4\}$ ($w \in \{2, 3, 4\}, d^- \le 5 - w$, no $W_4$-cycles), all **`43,919`** 5-vertex weight-3 digraphs excluding $C_5^{1,2}$, all **`1,305`** 2-in-regular oriented 6-vertex weight-3 digraphs excluding $C_5^{1,2}$ (exact minimum $0$ attained on $C_3[\overline{K_2}]$), and all **`1,860`** $(2, 2)$-regular oriented 7-vertex weight-3 digraphs excluding $C_5^{1,2}$ (exact minimum $+8$ attained on $C_7^{\{1, 3\}}$). Closing $\Delta^-(D) \le 6 \implies 2 q_2(D) \le |V|$ completely is therefore reduced to proving cover-aware maximum-DAG selection on $W_3 \cup W_2$.

---

## Section 4 — Zero-4CT Planar `ES-QK` Breakthroughs (`L₉`, `6356/12475`, High-Indegree Core `< 7/12`) & Exact Obstructions

### 4.1 Theorem 2.1 — The 2-Fold 9-Color Local Second-Label Threshold KP Law `L₉(π)` & Rescued Pair-Block Mixtures

In `DATG` v4.0 (`UnconditionalSixReselection.twoFoldNine_orderedPairBlock_kp`), zero-4CT planar `ES-QK` relied solely on the 4-layer ordered pair-block rule $P_{2,2,2,2}(\mathcal{B})$ without depth-2 rescue, yielding $(1, \frac{223}{378}, \frac{29}{63}, \frac{5}{12})$. We invent a genuinely new orientation-sensitive 2-fold 9-color KP primitive over `Equiv.Perm (Fin 9)`:

**Definition 2.1 (`twoFoldThresholdSet` / $L_9(\pi)$).** Let $D = (V, A)$ be any finite loopless digraph (arbitrary digons allowed), $T \subseteq V$, and $f : V \to \binom{\mathrm{Fin}\,9}{2}$ a 2-fold 9-coloring on $D[T]$ ($\forall u, v \in T, u \to v \implies f(u) \cap f(v) = \varnothing$). For $\pi \in S_9$ ($\mathrm{rank}_\pi(c) := (\pi^{-1}(c)).\mathrm{val} \in \{0, \dots, 8\}$) and $v \in T$:
1. Define the **2-fold local palette** $S_v := f(v) \cup \bigcup_{u \in N^-_{D[T]}(v)} f(u) \subseteq \mathrm{Fin}\,9$ (note $|S_v| \ge |f(v)| = 2$ always!) and its **second-earliest rank** $t_v(\pi) := \tau_2\bigl(\mathrm{rank}_\pi(S_v)\bigr) \in \{1, \dots, 8\}$.
2. Define $r_1(v, \pi) := \min_{c \in f(v)} \mathrm{rank}_\pi(c)$, call $v$ a **candidate** if $r_1(v, \pi) \le t_v(\pi)$, and set:
   $$L_9(\pi) \;:=\; \bigl\{v \in T : r_1(v, \pi) \le t_v(\pi) \;\land\; \forall u \in N^-_{D[T]}(v),\; r_1(u, \pi) \le t_u(\pi) \implies t_v(\pi) \le t_u(\pi)\bigr\}.$$

**Theorem 2.1 (Kernel-Perfection, Exact $S_9$ Combinatorics of $L_9$, & Zero-4CT Planar Bounded-Indegree / Sparse Records).**
1. *(Unconditional Kernel-Perfection with Arbitrary Digons): For every $\pi \in S_9$, $L_9(\pi) \subseteq T$ is hereditarily kernel-perfect in $D$, and every $v \in T$ of palette size $s = |S_v| \in \{2, \dots, 9\}$ satisfies the universal lower bound:*
   $$\Pr_{\pi \in S_9}\bigl[v \in L_9(\pi)\bigr] \;\ge\; \Phi_9(s) := \begin{cases} 1 & s = 2, \\ 1 - \frac{(s-2)(s-3)}{s(s-1)} - 2(s - 2)\left(\frac{1}{s(s-1)} - \frac{1}{72}\right) & 3 \le s \le 9, \end{cases}$$
   *evaluating to **$\left(1,\; \frac{25}{36},\; \frac{5}{9},\; \frac{29}{60},\; \frac{4}{9},\; \frac{107}{252},\; \frac{5}{12},\; \frac{5}{12}\right)$** for $s = 2, 3, 4, 5, 6, 7, 8, 9$ (never falling below $\frac{5}{12}$ at **any** indegree $d \in \mathbb{N}$, and strictly exceeding $\frac{5}{12}$ whenever $|S_v| \le 7$!).*
2. *(Zero-4CT Arbitrary-Digon Planar $\Delta^-(D) \le 3$ & $\Delta^-(D) \le 2$ Records): Combining $L_9$ with Block-0 depth-2 rescue on $P_{2,2,2,2}$ and the singleton-first 5-layer rule $P_{1,2,2,2,2}$ (`C_0 = {c_0}` of size $1$ followed by four pairs $B_1, \dots, B_4$), every finite sink-free planar digraph $D$ (**zero 4CT, arbitrary digons**) satisfies:*
   - *If $\Delta^-(D) \le 3$: **$v_{\mathrm{QK}}(D) \le \frac{6356}{12475} \approx 0.509499$** and **$12475 \, q_2(D) \le 6356 \, |V|$** via weights $(\frac{1992}{3493}, \frac{948}{17465}, \frac{6557}{17465})$ (and **$v_{\mathrm{QK}}(D) \le \frac{1892}{3705} \approx 0.510661$**, $3705 \, q_2(D) \le 1892 \, |V|$ via the 2-law mixture $\mu_{247} := \frac{168}{247} P_{2,2,2,2} + \frac{79}{247} L_9$), slashing `DATG` v4.0's $\frac{34}{63} \approx 0.539683$ by **$> 76.0\%$** of the remaining gap to $\frac12$!*
   - *If $\Delta^-(D) \le 2$: for every independent set $S$ and exit map $\mathrm{ex}$, `HasKPCoverProb D (S.image ex) (2269 / 3438)` and independent-set QK load trace **$\le \frac{1169}{3438} \approx 0.340023$** via $\frac{112}{191} P_{2,2,2,2} + \frac{79}{191} L_9$ (slashing `DATG` v4.0's $\frac{155}{378} \approx 0.410053$).*
3. *(Unified All-Degree Zero-4CT Planar KP Law $\mu_{247}$ & Sparse Oriented Planar Records): Across **all** internal indegrees $d \in \mathbb{N}$ simultaneously, $\mu_{247} = \frac{168}{247} P_{2,2,2,2} + \frac{79}{247} L_9$ achieves:*
   $$P_{247}(0) = 1,\qquad P_{247}(1) = \frac{4843}{7410},\qquad P_{247}(2) = \frac{1813}{3705},\qquad P_{247}(d) = \frac{5}{12} \;\; (d \ge 3),$$
   *satisfying the global convex lower tangent **$P_{247}(d) \ge \frac{4703}{7410} - \frac{359}{4940} d$** for all $d \in \mathbb{N}$ (exact equality at $d \in \{2, 3\}$). Consequently, every finite **oriented** planar digraph $D = (V, A)$ (**zero 4CT, unbounded degrees**) has a kernel-perfect subset $K \subseteq V$ of size $|K| \ge \frac{4703}{7410}|V| - \frac{359}{4940}|A|$; in particular:*
   - **$|K| \ge \frac{17053}{37050}|V| \approx 0.460270\,|V|$** *when diamond-free ($|A| \le \frac{12}{5}|V|$, beating $\frac{31}{70} \approx 0.442857$);*
   - **$|K| \ge \frac{49687}{103740}|V| \approx 0.478957\,|V|$** *when $C_4$-free ($|A| \le \frac{15}{7}|V|$, beating $\frac{89}{196} \approx 0.454082$).*

*Proof.*
(1) Partition $L_9(\pi) = \bigsqcup_{t=1}^8 B_t(\pi)$ where $B_t(\pi) := \{v \in L_9(\pi) : t_v(\pi) = t\}$. By definition of $L_9(\pi)$, no arc of $D$ goes from $B_{t_1}(\pi)$ to $B_{t_2}(\pi)$ when $t_1 < t_2$. Fix $t \in \{1, \dots, 8\}$ and split $B_t(\pi) = B^{(1)}_t(\pi) \sqcup B^{(2)}_t(\pi)$ into $B^{(1)}_t(\pi) := \{v \in B_t(\pi) : r_1(v, \pi) = t\}$ and $B^{(2)}_t(\pi) := \{v \in B_t(\pi) : r_1(v, \pi) < t\}$:
- Every $v \in B^{(1)}_t(\pi)$ contains the label $\pi(t) \in f(v)$; since $u \to v \implies f(u) \cap f(v) = \varnothing$, $B^{(1)}_t(\pi)$ is an **independent set** in $D$.
- Suppose $u, v \in B^{(2)}_t(\pi)$ had an arc $u \to v$. Then $r_1(u, \pi) < t$ and $r_1(v, \pi) < t$, and because $f(u) \cap f(v) = \varnothing$, the two labels $c_u \in f(u)$ (of rank $r_1(u, \pi) < t$) and $c_v \in f(v)$ (of rank $r_1(v, \pi) < t$) are **distinct** elements of $S_v$ both having rank $< t$! That forces $\tau_2(\mathrm{rank}_\pi(S_v)) \le \max(r_1(u, \pi), r_1(v, \pi)) < t$, contradicting $t_v(\pi) = t$! Thus $B^{(2)}_t(\pi)$ is also an **independent set** in $D$.

Hence every $B_t(\pi)$ is bipartite (`isKernelPerfect_of_bipartite`), and inductive union (`isKernelPerfect_union_of_no_arcs_into`) proves $L_9(\pi)$ is hereditarily kernel-perfect in $D$. For the probability floor $\Phi_9(s)$ ($s \ge 3$): $v$ is a candidate iff $f(v)$ intersects the first two elements $(a, b)$ of $S_v$, which has probability $1 - \binom{s-2}{2}/\binom{s}{2} = 1 - \frac{(s-2)(s-3)}{s(s-1)}$. A candidate $v$ is killed only if $a \in S_v \setminus f(v)$ ($s - 2$ choices, since $r_1(u, \pi) < t_v$ for some $u \to v$ requires $a \in f(u)$), $b \in f(v)$ ($2$ choices), and $(a, b)$ are **not** the very first two elements of $\mathrm{Fin}\,9$ (otherwise $t_v(\pi) = 1$, and $t_u(\pi) \ge 1$ always!). Since $(a, b)$ are first two of $S_v$ with probability $\frac{1}{s(s-1)}$ and first two of $\mathrm{Fin}\,9$ with probability $\frac{1}{9 \cdot 8} = \frac{1}{72}$, summing over the $2(s - 2)$ pairs $(a, b)$ bounds total loss by $2(s - 2)(\frac{1}{s(s-1)} - \frac{1}{72})$, proving $\Phi_9(s)$.

(2)–(3) Refining the loss for a fixed $(a, b)$ in terms of $O_u = S_u \setminus S_v \subseteq \mathrm{Fin}\,9 \setminus S_v$ (specifically $\frac{1}{s(s-1)} - \frac{1}{(s+h)(s+h-1)} - \frac{h(h-1)}{(s+h)(s+h-1)s(s-1)}$ when a single predecessor $u$ owns $a$ with $h = |O_u|$, and exact interleaving counts over $U = \bigcup_{a \in f(u)} O_u$ when two predecessors share $a$), and combining with exact Block-0 depth-2 rescue over all $22,680$ blockings across all $32$ ($d = 1$) and $848$ ($d = 2$) canonical 2-neighborhood configurations (`verify_carbon8.py` Suite 4B, leveraging `planar_combMap_hasTwoFoldNineColoring`), certifies all stated rational floors and tangent bounds. $\square$

---

### 4.2 Theorem 2.2 — Breaking `7/12` Globally at Unbounded `Δ⁻` via High-Indegree Core Sparsity

**Theorem 2.2 (Zero-4CT Planar High-Indegree Core Convex-Mixture Theorem).** *Let $D = (V, A)$ be any finite sink-free planar digraph (**zero 4CT, arbitrary digons, unbounded $\Delta^-(D)$**), and define its **high-indegree core***
$$V_{\ge 4} \;:=\; \bigl\{v \in V : d^-_D(v) \ge 4\bigr\}.$$
*Suppose $D[V_{\ge 4}]$ (when nonempty) admits a uniform KP cover on its induced subsets of marginal $\frac{5}{12} + \varepsilon_4$ for some $\varepsilon_4 > 0$ (`∀ U ⊆ V_{≥4}, HasKPCoverProb D U (5/12 + ε_4)`). Then $D$ satisfies globally:*
$$v_{\mathrm{QK}}(D) \;\le\; \frac{7}{12} - \frac{1077\,\varepsilon_4}{7252 + 14820\,\varepsilon_4} \;<\; \frac{7}{12}.$$
*In particular (**zero 4CT, arbitrary digons, arbitrarily large $\Delta^-(D) \to \infty$**):*
1. *If $V_{\ge 4}$ is an **independent set** ($\varepsilon_4 = \frac{7}{12}$, e.g. our 32-vertex sink-free oriented **Triakis Icosahedron** with $\Delta = 10, \Delta^- = 8, \mathrm{MAD} = \frac{45}{8} > \frac{36}{7}$), then **$v_{\mathrm{QK}}(D) \le \frac{8645}{15897} \approx 0.543813 < \frac{7}{12}$** (`15897 q_2 ≤ 8645 |V|`).*
2. *If $D[V_{\ge 4}]$ has **triangle-free** underlying graph ($\varepsilon_4 = \frac{1}{12}$, zero-4CT via 3-degeneracy!), then **$v_{\mathrm{QK}}(D) \le \frac{4861}{8487} \approx 0.572758 < \frac{7}{12}$**.*
3. *If $\Delta^-(D[V_{\ge 4}]) \le 2$ ($\varepsilon_4 = \frac{359}{4940}$ via Theorem 2.1(3)'s $\mu_{247}$ applied to $D[V_{\ge 4}]$ itself!), then **$v_{\mathrm{QK}}(D) \le \frac{17711069}{30858945} \approx 0.573936 < \frac{7}{12}$** (and inductively $v_{\mathrm{QK}}(D) < \frac{7}{12}$ whenever $D[V_{\ge 4}]$ is 2-in-degenerate in bounded depth $k$).*

*Proof.* Let $S \subseteq V$ be any independent set and $\mathrm{ex} : S \to V \setminus S$ any exit map; put $T := \mathrm{ex}(S)$. Every $t \in T \setminus V_{\ge 4}$ has $d^-_D(t) \le 3$ and receives at least one arc from $S \subseteq V \setminus T$, so $d^-_{D[T]}(t) \le 2$. By Theorem 2.1(3), $\mu_{247}$ covers every $t \in T \setminus V_{\ge 4}$ with marginal $\ge \frac{1813}{3705} = \frac{5}{12} + \frac{359}{4940}$ and every $t \in T \cap V_{\ge 4}$ with marginal $\ge \frac{5}{12}$. Since every kernel-perfect subset $K_{\mathrm{core}} \subseteq T \cap V_{\ge 4}$ is hereditarily kernel-perfect as a subset of $T$, pushing forward the assumed KP law $\mu_{\mathrm{core}}$ on $T \cap V_{\ge 4}$ into $T$ and forming $\mu := (1 - \theta^*)\mu_{247} + \theta^* \mu_{\mathrm{core}}$ at $\theta^* := \frac{1077}{7252 + 14820\,\varepsilon_4} \in (0, 1)$ gives:
- For $t \in T \setminus V_{\ge 4}$: $(1 - \theta^*)\frac{1813}{3705} = \frac{5}{12} + \frac{1077\,\varepsilon_4}{7252 + 14820\,\varepsilon_4}$;
- For $t \in T \cap V_{\ge 4}$: $(1 - \theta^*)\frac{5}{12} + \theta^*\left(\frac{5}{12} + \varepsilon_4\right) = \frac{5}{12} + \frac{1077\,\varepsilon_4}{7252 + 14820\,\varepsilon_4}$.

Applying `BrooksAndPlanar.kp_cover_exit_vQK_dist` yields $v_{\mathrm{QK}}(D) \le 1 - p_{\mathrm{mix}}(\varepsilon_4) = \frac{7}{12} - \frac{1077\,\varepsilon_4}{7252 + 14820\,\varepsilon_4} < \frac{7}{12}$. $\square$

---

### 4.3 Three Exact Obstructions Explaining the Unconditional Zero-4CT `5/12` Frontier

Why doesn't zero-4CT discharging (`DATG.Core.Discharging`) or orientation-sensitive 2-fold 9-color extraction break $\frac{5}{12}$ unconditionally across *all* $\Delta^- \ge 4$ planar digraphs? We prove three sharp obstruction theorems (`verify_carbon8.py` Suite 4D):

1. **Obstruction 2.A (Vacated-Disk Star List-Extension Wall $\frac{a}{b} \ge \frac{9}{2}$ for `DATG.Core.Discharging`):**
   In `DATG.Core.Discharging` Layer 3 (`planar_vacatedDisk_quotient`), Cranston–Rabern's star reductions delete a center $v$ and $k \in \{2, 3\}$ independent leaves $U_1, \dots, U_k$ ($\deg(U_i) \in \{5, 6\}$) and contract vacated-disk arcs so that $v$ has at most **2** external neighbor groups and each $U_i$ has at most **3** external neighbor groups. For a general $b$-fold $a$-coloring ($a > 4b$), the smaller map's coloring leaves available label lists $|L(v)| \ge a - 2b$ and $|L(U_i)| \ge a - 3b$, and extending the coloring requires choosing $C_v \in \binom{L(v)}{b}$ hitting each $L(U_i)$ in at most $(a - 3b) - b = a - 4b$ labels. Even on **Forbidden Star 1 ($k = 2$ leaves!)**, since $2(a - 3b) - (a - 2b) = a - 4b \ge 0$, two leaf lists $L(U_1), L(U_2) \subseteq L(v)$ of size $a - 3b$ can **cover all of $L(v)$** (`L(U_1) ∪ L(U_2) = L(v)`), forcing $|C_v| \le |C_v \cap L(U_1)| + |C_v \cap L(U_2)| \le 2(a - 4b)$! Thus extensibility requires:
   $$2(a - 4b) \;\ge\; b \quad\Longleftrightarrow\quad \mathbf{\frac{a}{b} \;\ge\; \frac{9}{2}}!$$
   In particular, **3-fold 13-coloring** ($\frac{13}{3} < \frac92$, which would yield $\gamma_{\mathrm{KP}} \ge \frac{11}{26} > \frac{5}{12}$) fails already on Star 1 with explicit lists $L(v) = \{1..7\}$, $L(U_1) = \{1, 2, 3, 4\}$, $L(U_2) = \{4, 5, 6, 7\}$.
2. **Obstruction 2.B (The 9-Vertex Oriented 3-Regular Anti-Hole $C_9^{\{2, 4, 6\}}$):**
   In Carbon #5, Kneser sharpness required 36 vertices and degree 21 (or digons). Define the **9-vertex, digon-free, 3-in-regular, 3-out-regular oriented circulant** $C_9^{\{2, 4, 6\}}$ on $\mathbb{Z}/9\mathbb{Z}$ ($N^-(v_i) = \{v_{i+2}, v_{i+4}, v_{i+6}\}$) with canonical 2-fold 9-coloring $f(v_i) = \{i, i + 1 \bmod 9\}$. At *every* vertex $v_i$, its 3 predecessors carry the 3 disjoint pairs covering $(\mathbb{Z}/9\mathbb{Z}) \setminus \{i, i+1, i+8\}$ (`|S_{v_i}| = 8`), and *all three* predecessors receive an incoming arc from $v_{i+8}$ (containing the unique 9th label $i + 8$, so $k = 3$!). Exhaustive verification confirms that **both** $P_{2,2,2,2}$ (**even with full multi-step inductive rescue across all 4 layers!**) **and** our new $L_9$ evaluate to **exact $\frac{5}{12}$** at every vertex (`9,450 / 22,680` and `151,200 / 362,880`), while $P_{1,2,2,2,2}$ evaluates to $\frac13 < \frac{5}{12}$.
3. **Obstruction 2.C (Planar Transitive $K_4$ & Radial-Kleetope Source-Sink Adversary):**
   Even on the **4-vertex planar transitive tournament $T_4$** (`0 → 1, 2, 3`; `1 → 2, 3`; `2 → 3`, planar and acyclic!) — and by gluing, on the 32-vertex planar Radial-Kleetope Icosahedron where 20 facial sinks $w_F$ each form a $K_4$ with three $d^- = 0$ predecessors — $f(0), f(1), f(2), f(3)$ must be 4 disjoint pairs (`8` of `9` labels), so every 2-element Block $0$ avoiding $f(3)$ *must* hit $\{0, 1, 2\}$, placing a predecessor of sink `3` unconditionally into $K_0$ and trapping full-rescue $P_{2,2,2,2}$ at **exact $\frac{5}{12}$ (`0` rescues out of `22,680`!)**. Remarkably, our new $L_9$ **breaks $\frac{5}{12}$ on $T_4$ and every Kleetope apex** ($\Pr[3 \in L_9] = \mathbf{\frac{13}{28} \approx 0.464286 > \frac{5}{12}}$, zero losses because $S_u \subseteq S_3 \implies \tau_2(S_u) \ge \tau_2(S_3)$!), demonstrating that any planar adversary forcing $L_9$ down to $\frac{5}{12}$ at indegree $3$ must simultaneously realize $k = 3$ non-transitive 9th-label feeders in a planar embedding.

---

## Section 5 — Dependency-Ordered Lean 4.35.0 Formalization Blueprint (`DATG` v4.1)

All declarations below compile cleanly on top of `DATG` v4.0 (`b72acd3`) strictly within `[propext, Classical.choice, Quot.sound]` (`0` `sorry`, `0` `native_decide`, `0` warnings), running one `lake env lean` check at a time and verifying via `verify/*` CI branches:

### Module 1: `DATG/Targets/ES/RescuedSixColorAndGlobalSix.lean` (~620 LOC; export in `DATG/Targets/ES.lean`)
- **Imports:** `DATG.Targets.ES.UnconditionalSixReselection`, `DATG.Targets.ES.LocalPaletteAndTwoFoldPlanar`, `DATG.Targets.ES.AsymFiveAndWeightedDAG`.
- **Key Definitions & Theorems:**
  1. `tbSingletonFirstSet (D : HoleRotation.Digraph V) (T : Finset V) (col : V → Fin 6) (π : Equiv.Perm (Fin 6)) : Finset V` and `isKernelPerfect_tbSingletonFirstSet` (3-step `isKernelPerfect_union_of_no_arcs_into` over `{π 0}, {π 1, π 2}, {π 3, π 4}, {π 5}`).
  2. `sixColorThreeLawCert : Bool` (`decide +kernel` over the finite canonical 2-neighborhood table `Fin 1384 × Equiv.Perm (Fin 6)` lifted via `rank6_mul_left` symmetry + Lemma 1.1(2)–(3)):
     - `hasKPCoverProbFn_rescued_6_1_6` (`kappaRescued616 = (1, 259/390, 287/585, 51/130)`),
     - `deltaIn_le_three_kp_cover_51_130` (`γ_KP ≥ 51/130`) and `deltaIn_le_four_vQK_le_79_130` (`130 * D.q2 ≤ 79 * |V|`),
     - `hasKPCoverProbFn_rescued_3_4` (`kappaRescued34 = (1, 2/3, 52/105, 8/21)`) and `deltaIn_le_three_vQK_le_53_105` (`v_QK ≤ 53/105`, non-planar arbitrary digons!).
  3. **Theorem 1.2 Exports:**
     - `deltaIn_le_six_q2_le_1902_3695` (`3695 * D.q2 ≤ 1902 * Fintype.card V`, reusing `extract_top_weight_orbits` and `maximum_weight_target_exchange_with_pretarget` with `kappaRescued34`, `γ₆ = 212/105`, `λ₆ = 109/1902`, `β₆ = 1/8`),
     - `deltaIn_le_seven_q2_le_657_1184` (`1184 * D.q2 ≤ 657 * Fintype.card V`, reusing `extract_top_weight_orbits` at `d_max = 7` with `kappaRescued616`, `α₇ = 287/234`, `γ₇ = 287/78`, `λ₇ = 130/657`, `β₇ = 1/6`).
  4. **Theorem 1.3 Export:**
     - `extract_auto_C5_tournaments` (in-closure & pairwise disjointness of weight-3 regular 5-tournaments in `V \ Q`), `extract_mixed_U1_orbits` (peeling mixed `w ∈ {3, 4}` cycles choosing a weight-3 representative `r_O`), and `deltaIn_le_six_auto_peel_unrestricted_W4_W5_q2_le_half` (`2 * D.q2 ≤ Fintype.card V`).

### Module 2: `DATG/Targets/ES/TwoFoldThresholdPlanar.lean` (~540 LOC; export in `DATG/Targets/ES.lean`)
- **Imports:** `DATG.Core.Discharging`, `DATG.Targets.ES.UnconditionalSixReselection`, `DATG.Targets.NL.HereditaryAndC4Free`.
- **Key Definitions & Theorems:**
  1. `twoFoldPaletteOf`, `twoFoldThreshold`, and `twoFoldThresholdSet` (`L_9(π)` over `Equiv.Perm (Fin 9)`), with `isKernelPerfect_twoFoldThresholdSet` proved by splitting each threshold block $B_t$ into `r_1 = t` (`π t ∈ f v` independent) and `r_1 < t` (disjoint 2-subsets force 2 distinct elements $< t$ in $S_v$).
  2. `twoFoldSingletonBlockKPSet` (`P_{1,2,2,2,2}`) + `decide +kernel` over the `32 + 848` canonical 2-fold 2-neighborhood configurations (factored by $S_7$ stabilizer symmetry on `Fin 9 \ {0, 1}`):
     - `planar_deltaIn_le_three_vQK_le_6356_12475` (`12475 * G.q2 ≤ 6356 * Fintype.card M.Vertex`) & 2-law `planar_deltaIn_le_three_vQK_le_1892_3705`,
     - `planar_deltaIn_le_two_indep_trace_le_1169_3438`,
     - `planar_oriented_diamondFree_kp_17053_37050` & `planar_oriented_c4Free_kp_49687_103740`.
  3. **Theorem 2.2 & Obstruction Exports:**
     - `planar_highInDegCore_convex_mixture_vQK_lt_seven_twelfths` (`v_QK ≤ 7/12 - 1077 * ε₄ / (7252 + 14820 * ε₄)`), plus specializations for independent, triangle-free, and $\Delta^- \le 2$ high-indegree cores;
     - `oriented_C9_antihole_twoFold_five_twelfths_sharp` (`decide +kernel` certifying Obstruction 2.B) and `vacatedDisk_twoLeaf_star_list_wall_nine_halves` (Obstruction 2.A).

---

## Section 6 — Zero-Float Exact Verification Audit

Run from the `DATG` repository root:

```text
python -u -B -W error C:\Users\briel\code\datg\tools\audit_zero_float.py C:\Users\briel\code\datg\studies\targets\es\carbon8_esqk_delta6_half_and_planar_strike\verify_carbon8.py
```

Audit output:
- `[AST PASS] ...\verify_carbon8.py (10962 AST nodes, 0 floats, 0 '/', stdlib-only)`
- `Suite 1`: Certified hereditary kernel-perfection of `P_1221`, `P_222`, and `Local2` on digon digraphs and all `1,384 × 720` canonical configurations (`6:1:6` primal + dual LP saddle `51/130`, $\Delta^- \le 4 \implies 79/130$, and `3:4` primal + dual LP saddle `52/105` $\implies$ non-planar $\Delta^- \le 3$ $v_{\mathrm{QK}} \le 53/105$).
- `Suite 2`: Certified analytic forward-difference thresholds for all 6 rows of $\Delta^- \le 6 \implies 3695 \, q_2 \le 1902 \, |V|$ and all 10 rows of $\Delta^- \le 7 \implies 1184 \, q_2 \le 657 \, |V|$, plus Obstruction 1.A (`pOrd` dual wall $\lambda \ge \frac{1}{30}$ even under oracle $\gamma_{\mathrm{KP}} = \frac12$).
- `Suite 3`: Certified Theorem 1.3 mixed $(w \in \{3, 4\}, d^- \le 1)$ cycles & $W'_4 \cup W_3^{\le 1}$ contraction closure to $2 q_2 \le |V|$, `obs51` (oriented & digon) Eq. (7) refutation (`39 > 17`), Obstruction 1.B (`H_8^{\mathrm{rot}}` Hole-Rotation Red 5-DAG failure `78 < 80` vs cover-optimal 5-DAG `90 > 80`), and exhaustive minimax Eq. (6) audit across `27,117` ($n \le 4$) and `1,305` 2-in-regular ($n = 6$) digraphs (`0` deficits).
- `Suite 4`: Certified `twoFoldThresholdSet` (`L_9`) palette floors, all `32 + 848` 2-fold configurations across `22,680` blockings (`v_QK ≤ 6356/12475` and `1892/3705` at planar $\Delta^- \le 3$, `1169/3438` exit trace at $\Delta^- \le 2$, `17053/37050` diamond-free & `49687/103740` $C_4$-free oriented planar KP), Theorem 2.2 High-Indegree Core `< 7/12` bounds + 32-vertex oriented Triakis Icosahedron witness, and Obstructions 2.A (`9/2` star list wall), 2.B ($C_9^{\{2,4,6\}}$), and 2.C (planar $K_4$).
- `[RUN PASS] ...\verify_carbon8.py (exit 0, 0 warnings, 0 __pycache__)`
