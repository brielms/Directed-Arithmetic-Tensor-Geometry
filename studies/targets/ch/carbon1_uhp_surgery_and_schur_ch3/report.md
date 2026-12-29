# Carbon #1 Mathematical Strike: Many-Gate Surgery & Disjoint-Packing Trap Charging Beyond $\delta = q + 1$ (`Fusion A`) and Positive-Support Inhomogeneous Schur Rewards for Dense `CH(3)` (`Fusion D`)

**Study Path:** `studies/targets/ch/carbon1_uhp_surgery_and_schur_ch3/`  
**Verification Suite:** `verify_carbon1.py` (`14,177` AST nodes, `0` floats, `0` `/`, pure Python stdlib, `[AST PASS]` + `[RUN PASS]` under `tools/audit_zero_float.py` with `python3 -u -B -W error`, `0` warnings, `0` `__pycache__`).

---

## Executive Summary & Analytic-vs.-Finite Ledger

This study executes a two-front mathematical strike extending the sovereign `DATG` Caccetta–Häggkvist (`CH`) architecture from Studies #119, #120, #123, and #124:

1. **Track A (`Fusion A` — CH Beyond $\delta = q + 1$ via Dynamic Weight-and-Incidence Surgery & Disjoint-Packing Trap Charging):**
   - **Exact Many-Gate Transfer Law, Simultaneous Transition-Graph Criterion, & Diameter $\le q$ Rigidity (Theorem A.1):** We prove the exact three-way characterization for single-vertex contraction `transferGraph G u z` ($u \ne z$, $\neg G.\mathrm{adj}\ z\ u$):
     $$\mathrm{QFree}(\mathrm{transferGraph}\ G\ u\ z,\ q) \;\Longleftrightarrow\; \forall a \in I_G(u),\ \operatorname{dist}_{G - u}(z, a) \ge q \;\Longleftrightarrow\; \operatorname{dist}_G(z, u) > q,$$
     its multi-gate 2-step corollary (and 6-vertex 2-gate sharpness counterexample), the simultaneous multi-arc transition-digraph law for $G_0 \cup E_{\mathrm{new}}$, and the support-minimal rigidity theorem that every vertex-minimal counterexample to any fixed-floor ($w(v) \ge 1$) order bound has **directed diameter $\le q$**.
   - **Shattering Local Walls 1 & 2 at $0 < \delta \le q + 2$ (Theorem A.2):** For **all $q \ge 2$** and **arbitrary real vertex weights $w(v) \ge 1$**:
     - *Wall 1 shattered (`backBall_card_le_q_of_lt_succ_succ`):* Whenever $X$ is sourceless in $G[X]$, $\gamma = q - j + 1 \le q - 1$, and $w(B_\gamma(c)) < \delta \le q + 2$ (so $|B_\gamma(c)| \le q + 1$), **every strict backward prefix satisfies $|B_{h-1}(c)| \le q$ for $1 \le h \le \gamma$**. No cyclic prefix $B_{h-1}$ can ever occur at $\delta \le q + 2$.
     - *Wall 2 shattered locally via `IsLightTrap2` and Disjoint-Packing Charge $N_{\mathrm{pack}}$:* Defining `IsLightTrap2 G w q δ T` on sourceless, sink-free subsets $T$ with $q + 1 \le |T| \le q + 2$ and deficit $\lambda_T = 2\delta - w(T \cup O_G(T)) > 0$, we replace additive powerset sums (which overcharge overlapping 2-branch traps $T_3 = T_1 \cup T_2$, giving $\sum \lambda_T = 3$ where the true deficit is $1$) by the maximum pairwise-disjoint packing sum $N_{\mathrm{pack}}(G, w, q, \delta, S)$. We prove **Universal Union-Mass Monotonicity** $w'(T \cup O_{G'}(T)) \ge w(T \cup O_G(T))$ (valid for all $\delta > 0$ with zero common-exit assumptions) and **Complete Case-B Exclusion at $\delta \le q + 2$**, establishing exact transfer monotonicity $N_{\mathrm{pack}}(G', w', q, \delta, S) \le N_{\mathrm{pack}}(G, w, q, \delta, S)$ and the zero-table local seed-ball inequality
       $$(j - 1)\delta + \min\{s,\ 2(q - j + 1)\} \;\le\; w(J_j(R)) + N_{\mathrm{pack}}(G, w, q, \delta, J_{j-1}(R)),$$
       together with an **All-$\delta$ Radius-2 Sink Lemma** removing the $2\gamma$ cap at $j = 2$.
   - **Zero-Table Trap-Free Second-Subdiagonal Theorem & Global Walls at $d = q + 2$ (Theorem A.3):** Whenever $N_{\mathrm{pack}} = 0$ and $0 < \delta \le q + 2$, half-radius ball growth and $W \ge q\delta + \frac{\sum w(v)^2}{W} \ge q\delta + 1$ hold with **zero tables and zero sampling** for **all even $q = 2k \ge 2$** and **all $q \in \{1, 2, 3\}$** (and $W \ge q\delta + (q + 2 - \delta)$ for odd $q \ge 5$). We then exhibit the **explicit 9-vertex out-prime `QFree(3)` Global Wall A witness** at $q = 3, d = 5$ proving that past $\delta = q + 1$, `IsOutPrime` no longer eliminates light $(q+1)$-cycles and $T \cap J_{q-k+1}(B_T) = \varnothing$ fails via external 2-chords $y_1 \to z \to y_2$ of closed-walk length $q + 1$.
   - **Three Explicit Counterexample Families Blocking $k = 2$ (`|W_h| = 2`) Separator Surgery (Theorem A.4):** We prove that local seed-ball inequalities fail past $\delta = q + 2$ even when **completely trap-free**, via:
     1. An infinite algebraic trap-free `QFree(3)` family $\mathcal{G}_{3, r}$ ($r \ge 2, d = 3r$, $|J_3(R)| = 8r + 1 < 9r = 3d$, deficit $r - 1 \to \infty$) and a **16-vertex support-minimal irreducible trap-free `QFree(3)` counterexample** $(G^*, w^*, R^*)$ at $d = 6$ with $w^*(J_3(R^*)) = 17 < 18$, $N_{\mathrm{pack}}(X^*) = 0$, and **0 legal $|X|$-reducing single-vertex transfers**;
     2. The **Split-Gate Cross-Return Gadget** (`|W_3| = 2`, all $q \ge 4$) blocking both candidate gate exits $u_0 \mapsto z_1$ and $u_0 \mapsto z_2$ with $(q-1)$-cycles;
     3. The **Nonseed Twin-Parent Forward-Depth Jump Gadget** (`|W_3| = 2`, $q = 4$) surviving unique-parent deletion and preserving `QFree(4)` while failing $|X'| < |X|$.

2. **Track B (`Fusion D` — Dense `CH(3)` via Positive-Support Inhomogeneous Schur Rewards):**
   - **Sovereign Inhomogeneous Schur Engine, Chain-1/Chain-2 Diagonal Conjugacy, Reward Tower, & Constructive Kac–Poisson `DPCG` Duality (Theorem B.1):** For any irreducible row-stochastic $P$ and retained set $S \ne \varnothing$ ($I = S^c$, $N = (I_{II} - P_{II})^{-1} \ge 0$), we establish exact stationary conservation $\pi^\top g = \pi_S^\top \widehat{g}_S$ ($\widehat{g}_S = g_S + P_{SI} N g_I$), exact diagonal conjugacy $I - L = q \operatorname{diag}(s)(I - P)$ and $\widehat{g}^{(L)}_S = \operatorname{diag}(s_S)\widehat{g}^{(P)}_S$ with $\pi_i = \frac{m_i s_i}{\sum_k m_k s_k}$, the Crabtree–Haynsworth iterated reward tower law, cut-separator branch additivity, and an explicit **pinned M-matrix Kac–Poisson potential** $h_S$ leveling $\widehat{g}_S + (I_{SS} - T_S) h_S = \frac{\pi^\top g}{\pi(S)}\mathbf{1}_S$.
   - **Unconditional `WeightedCH D 3` & Strict $C < 1$ on All Unidirectional 3-Block Biregular `QFree(3)` Digraphs (Theorem B.2):** For *every* 3-block biregular `QFree(3)` digraph with unidirectional cross-arcs $V_0 \to V_1 \to V_2 \to V_0$ (arbitrary internal `QFree(3)` degrees and arbitrary shortcut density), 3-cycle pigeonhole plus steady-state flux balance proves **$C = m^\top (I + 3A) m < 1$ strictly** under positive load (covering both $\max p \le 2/3$ and $p_{01} > 2/3$), closing the entire $[0, 2]$ power-tilt window and — via block averaging and `SignedSupport` minimal-support reduction — proving **unconditional `WeightedCH D 3`**.
   - **12-Line Analytic Closure of Astra #120's Entire 4-Parameter Private-Periphery 3-Block Family $D(v, r, m, h)$ (Theorem B.3):** For every positive-load instance of $D(v, r, m, h)$ ($r, m, h \ge 1$, $3r + 1 \le v \le r(3m + 1) + 1$ — including the `9/17 > 1/2` ratio-breaking regime where reverse load $y_Z < 0$), we prove analytically in 12 lines that $w_1 > 5/9$ and **$C < 1$ strictly** (hence $\sigma > 1$, $\widehat{g}_X > 0$, and $\mathcal{S}^{(\beta)}_{D}(x) > 0$ for all $\beta \in [0, 2]$).
   - **Sharp Positive-Support Obstructions B.1 & B.2:**
     - *Obstruction B.1:* Even under **simultaneous primal and reverse positive load** ($x > 0$ and $y > 0$) on a **saturated bilateral antichain**, unshifted pointwise Schur rewards $\widehat{g}_S \ge 0$ can fail on independent sets: at $n = 9$ on self-converse $C_4[H, 1, 1, 1]$ for the 4-vertex independent set $S = \{0, 1, 4, 7\}$ ($\widehat{g}_{S, 4} = -\frac{418893}{338792668} < 0$), and at $n = 11$ on the SBA $C_4[G_8, 1^3]$ even for the **2-vertex independent pair** $S = \{2, 9\}$ ($\widehat{g}_{\{2, 9\}, 2} < 0$). Both are restored to exact uniform positivity by Theorem B.1's Kac–Poisson potential $h_S$.
     - *Obstruction B.2:* Our 3-cycle pigeonhole inequality $p_{12} + p_{20} \le 1$ (whenever $p_{01} > 0$) **refutes** Astra #120 §3.3's 256-denominator matrix ($p_{12} + p_{20} = \frac{775}{768} > 1$). However, on the **full** 3-block directed-bridge quotient polytope passing all 3-cycle pigeonhole, internal in-degree, and 3D weighted-SNC constraints, the exact tuple $(a_0, a_1, a_2, p_{01}, p_{10}, p_{12}, p_{20}) = (0, 0, \frac{3}{4}, \frac{1}{2}, \frac{1}{4}, \frac{1}{2}, \frac{1}{2})$ achieves **$C = \frac{555116}{555025} > 1$** ($C - 1 = +\frac{91}{555025} > 0$, while $\sigma = \frac{114}{107} > 1$ and $\mathcal{S}/\Lambda = \frac{6853}{159430} > 0$ still hold!), whereas Kneser's sumset theorem blocks $a_0 = a_1 = 0$ at $p_{01} = p_{12} = p_{20} = 1/2$ on actual 3-orbit Abelian group realizations (extremized on $\mathbb{Z}_{10}$ at $C = \frac{711099326}{712937405} < 1$).

### Summary Table: Analytic Proofs vs. Exact Finite Verifications

| Result | Scope & Parameters | Status | Method |
| :--- | :--- | :--- | :--- |
| **Theorem A.1** (Many-gate transfer, transition digraph, $\operatorname{diam} \le q$) | All $q \ge 1$, all finite digraphs, all real $w \ge 1$ | **Proved analytically** | Exact walk decomposition (`Suite 1` cross-checks 519 pairs) |
| **Theorem A.2** (Prefix acyclicity, union-mass & $N_{\mathrm{pack}}$ monotonicity, local $J_j(R)$ bound) | All $q \ge 2$, all $0 < \delta \le q + 2$, all real $w \ge 1$ | **Proved analytically** | Induction on $(j, |X|)$ + Case-B exclusion (`Suite 2` cross-checks) |
| **Theorem A.3** (Zero-table trap-free second-subdiagonal $W \ge q\delta + 1$) | All even $q \ge 2$ & $q \in \{1, 2, 3\}$, $0 < \delta \le q + 2$, $N_{\mathrm{pack}} = 0$ | **Proved analytically** | Half-radius double counting (`Suite 2` cross-checks) |
| **Global Wall A** (Out-prime light 4-cycle with $T \cap J_2(B_T) \ne \varnothing$) | $q = 3, d = 5$, $n = 9$ explicit witness | **Exact counterexample** | Explicit construction (`Suite 2`) |
| **Theorem A.4** ($\mathcal{G}_{3, r}$ family, 16v irreducible $G^*$, Split-Gate & Depth-Jump gadgets) | All $r \ge 2$ ($q = 3, d = 3r$); all $q \ge 4$ (`|W_3| = 2`) | **Proved analytically + exact finite check on 16v $G^*$** | Cyclic displacement bound + exhaustive transfer scan on $G^*$ (`Suite 3`) |
| **Theorem B.1** (Inhomogeneous Schur engine, conjugacy, tower, Kac–Poisson potential) | All finite irreducible chains / all $q > 0$, $(I + q A)x = \mathbf{1}, x > 0$ | **Proved analytically** | Bordered Schur complement & M-matrix algebra (`Suite 4`) |
| **Theorem B.2** (Unidirectional 3-block biregular $C < 1$, $[0, 2]$ tilt, `WeightedCH D 3`) | All finite unidirectional 3-block biregular `QFree(3)` digraphs | **Proved analytically** | 3-cycle pigeonhole + flux balance + `SignedSupport` (`Suite 5`) |
| **Theorem B.3** (Private-periphery 3-block $D(v, r, m, h)$ strict $C < 1$ & $\widehat{g}_X > 0$) | All integers $r, m, h \ge 1$, $3r + 1 \le v \le r(3m + 1) + 1$ with $x > 0$ | **Proved analytically** | 12-line rational inequality (`Suite 5` sweeps 5,428 tuples) |
| **Obstructions B.1 & B.2** ($C_4[H,1^3]$ 4-indep set, $C_4[G_8,1^3]$ 2-indep pair, $C = 555116/555025$ bridge quotient) | Explicit $n = 9, 11, 30$ graphs & $3 \times 3$ quotient | **Exact counterexamples** | Exact `Fraction` arithmetic (`Suite 5`) |

---

## Part I — Track A (`Fusion A`): CH Beyond $\delta = q + 1$ via Dynamic Weight-and-Incidence Surgery & Disjoint-Packing Trap Charging

### 1.1 Exact Many-Gate Surgery, Simultaneous Rewiring, and Directed Diameter $\le q$ Rigidity

Throughout Part I, $G = (V, E)$ is a finite loopless digraph (`DATG.Digraph V`), `QFree G q` means $G$ has no nonempty closed directed walk of length $\le q$, and `transferGraph G u z`, `transferWeight w u z` are the exact declarations in `DATG.Core.BackwardSeparator`:
$$G'.\mathrm{adj}\ a\ b \iff a \ne u \land b \ne u \land \bigl(G.\mathrm{adj}\ a\ b \lor (b = z \land a \ne z \land G.\mathrm{adj}\ a\ u)\bigr),$$
$$w'(z) = w(z) + w(u), \qquad w'(u) = 0, \qquad w'(x) = w(x)\quad (x \notin \{u, z\}).$$

#### Theorem A.1 (Exact Many-Gate Transfer Law, Simultaneous Transition-Graph Criterion, & Diameter $\le q$ Rigidity)
Let $q \ge 1$ and suppose $\mathrm{QFree}\ G\ q$, $u \ne z$, and $\neg G.\mathrm{adj}\ z\ u$.

1. **(Three-Way Exact Single-Contraction Equivalence):** With $G' = \mathrm{transferGraph}\ G\ u\ z$, the following are equivalent:
   - **(i)** $\mathrm{QFree}\ G'\ q$;
   - **(ii)** $\forall a \in I_G(u),\ \forall r \in \{1, \dots, q - 1\},\ \neg\mathrm{ReachIn}\ (G \setminus \{u\})\ r\ z\ a$ (when $q = 1$, vacuous since $\neg G.\mathrm{adj}\ z\ u$ prevents $a = z$);
   - **(iii)** $\forall r \in \{1, \dots, q\},\ \neg\mathrm{ReachIn}\ G\ r\ z\ u$ (equivalently $\operatorname{dist}_G(z, u) > q$).
2. **(Multi-Gate Two-Step Corollary & 6-Vertex Sharpness):** Suppose $B \subseteq V$ satisfies $u \in B$, $z \notin B$, $I_G(u) \subseteq B$, and **every** exterior entry tail $p \notin B$ into $B$ ($\exists b \in B,\ G.\mathrm{adj}\ p\ b$) admits a 1-step or 2-step directed walk to $z$ in $G$ ($G.\mathrm{adj}\ p\ z \lor \exists y,\ G.\mathrm{adj}\ p\ y \land G.\mathrm{adj}\ y\ z$). Then $\mathrm{QFree}\ G'\ q$.  
   *Sharpness:* Certifying only one of two entry gates is insufficient: on the 6-vertex `QFree(3)` 6-cycle $0 \to 1 \to 2 \to 3 \to 4 \to 5 \to 0$ with $B = \{1, 4, 5\}$, $u = 5$, $z = 2$, the exterior gates into $B$ are $\{0, 3\}$; gate $0$ has the 2-step walk $0 \to 1 \to 2$, uncertified gate $3$ has $\operatorname{dist}_G(3, 2) = 5 > 2$, and $\mathrm{transferGraph}\ G\ 5\ 2$ contains the 3-cycle $2 \to 3 \to 4 \to 2$. Conversely, on the 7-vertex strong `QFree(3)` digraph obtained from $0 \to 1 \to 2 \to 6 \to 3 \to 4 \to 5 \to 0$ by adding the chord $3 \to 1$, both gates $\{0, 3\}$ have 2-step walks $0 \to 1 \to 2$ and $3 \to 1 \to 2$, and $\mathrm{transferGraph}\ G\ 5\ 2$ is `QFree(3)`.
3. **(Simultaneous Multi-Arc Transition-Graph Criterion):** For any `QFree(q)` base digraph $G_0 = (V, E_0)$ and any batch of candidate non-loop arcs $E_{\mathrm{new}} \subseteq (V \times V) \setminus E_0$, define the weighted transition digraph $\mathcal{T}(G_0, E_{\mathrm{new}})$ on vertex set $E_{\mathrm{new}}$ with arc weight from $e = (a, b)$ to $f = (a', b')$ given by
   $$\omega(e, f) := 1 + \operatorname{dist}_{G_0}(b, a') \in \{1, 2, \dots\} \cup \{+\infty\}$$
   (taking $\operatorname{dist}_{G_0}(x, x) = 0$). Then $G_0 \cup E_{\mathrm{new}}$ is `QFree(q)` if and only if $\mathcal{T}(G_0, E_{\mathrm{new}})$ contains no nonempty closed directed walk of total weight $\le q$.
4. **(Support-Minimal Directed Diameter $\le q$ Rigidity):** Let $\delta > 0$, $M \in \mathbb{R}$, and suppose $(G, w)$ is a vertex-minimal (`|V|` minimal) nonempty `QFree(q)` digraph ($|V| \ge 2$) satisfying $w(v) \ge 1$ and $\mathrm{wOutDeg}\ G\ w\ v \ge \delta$ for all $v \in V$ with total mass $w(V) < M$. Then **every ordered pair $z \ne u$ satisfies $\operatorname{dist}_G(z, u) \le q$** (in particular, $G$ is strongly connected of directed diameter at most $q$).

**Proof.**
1. **(i) $\Rightarrow$ (ii):** Suppose $a \in I_G(u)$ and $G \setminus \{u\}$ has a walk $W$ from $z$ to $a$ of length $r \in \{0, \dots, q - 1\}$. Note $a \ne z$ because $\neg G.\mathrm{adj}\ z\ u$, so $r \ge 1$, and $a \ne u$ because $G$ is loopless (`QFree G 1`). Every arc of $W$ avoids $u$, so $W$ is intact in $G'$, and $G'.\mathrm{adj}\ a\ z$ holds by definition of `transferGraph`. Appending $a \to z$ yields a closed walk in $G'$ from $z$ to $z$ of length $r + 1 \le q$, contradicting $\mathrm{QFree}\ G'\ q$.  
   **(ii) $\Rightarrow$ (i):** Suppose $G'$ contains a nonempty closed walk of length $\le q$, and choose one $W' = (v_0 \to v_1 \to \dots \to v_m = v_0)$ of **minimum** length $m \in \{1, \dots, q\}$. No vertex of $W'$ is $u$ (as $u$ is isolated in $G'$). If $W'$ uses zero new arcs, then $W'$ is a closed walk in $G$ of length $m \le q$, contradicting $\mathrm{QFree}\ G\ q$. Otherwise $W'$ uses at least one new arc $a \to z$ ($a \in I_G(u)$, $\neg G.\mathrm{adj}\ a\ z$). Every new arc has head $z$; if $W'$ used two or more new arcs, then $z$ would appear at least twice among $v_0, \dots, v_{m-1}$, splitting $W'$ into two strictly shorter nonempty closed walks in $G'$, contradicting minimality of $m$. Hence $W'$ uses **unique** new arc $a \to z$. Rotating $W'$ to end with $a \to z$ gives a walk in $G \setminus \{u\}$ from $z$ to $a$ of length $m - 1 \le q - 1$, contradicting (ii).  
   **(ii) $\Leftrightarrow$ (iii):** If $W$ is a walk in $G \setminus \{u\}$ from $z$ to $a \in I_G(u)$ of length $r \le q - 1$, appending $a \to u$ gives a walk in $G$ from $z$ to $u$ of length $r + 1 \in \{1, \dots, q\}$. Conversely, if $G$ has a walk from $z$ to $u$ of length $\le q$, let $W = (z = x_0 \to x_1 \to \dots \to x_m = u)$ be a **shortest** walk in $G$ from $z$ to $u$, so $1 \le m \le q$ and $u \notin \{x_0, \dots, x_{m-1}\}$. Since $\neg G.\mathrm{adj}\ z\ u$, we have $m \ge 2$, so $a := x_{m-1} \in I_G(u)$ satisfies $a \ne z$, and $(x_0 \to \dots \to x_{m-1})$ is a walk in $G \setminus \{u\}$ from $z$ to $a$ of length $m - 1 \in \{1, \dots, q - 1\}$.
2. Suppose (iii) failed, so a shortest walk $W = (z = x_0 \to \dots \to x_m = u)$ in $G$ has length $1 \le m \le q$. Since $x_0 = z \notin B$ and $x_m = u \in B$, let $t \in \{1, \dots, m\}$ be the **first** index with $x_t \in B$, and set $p := x_{t-1} \notin B$. Because $I_G(u) \subseteq B$ and $p \notin B$, we cannot have $x_t = u$, so $t \le m - 1$ (forcing $m \ge 2$). By hypothesis $p$ has a walk of length $s \in \{1, 2\}$ to $z$ in $G$. Concatenating $(z = x_0 \to \dots \to x_{t-1} = p)$ with that $s$-step walk gives a closed walk at $z$ in $G$ of length $(t - 1) + s$. Since $\mathrm{QFree}\ G\ q$, we must have $(t - 1) + s \ge q + 1$, so $t \ge q + 2 - s \ge q$, contradicting $t \le m - 1 \le q - 1$. The 6-vertex counterexample and 7-vertex certified witness were checked explicitly above (and in `Suite 1`).
3. Any closed walk $W$ in $G_0 \cup E_{\mathrm{new}}$ of length $\ell \le q$ cannot stay entirely inside $G_0$ (as $\mathrm{QFree}\ G_0\ q$). Listing the occurrences of arcs of $E_{\mathrm{new}}$ along $W$ in cyclic order as $e_1, e_2, \dots, e_k$ ($k \ge 1$), the segment of $W$ between $\mathrm{head}(e_i)$ and $\mathrm{tail}(e_{i+1})$ (indices mod $k$) lies entirely in $G_0$ and therefore has length $\ge \operatorname{dist}_{G_0}(\mathrm{head}(e_i), \mathrm{tail}(e_{i+1}))$. Summing over $i = 1, \dots, k$ shows $(e_1 \to e_2 \to \dots \to e_k \to e_1)$ has weight $\le \ell \le q$ in $\mathcal{T}(G_0, E_{\mathrm{new}})$. Conversely, replacing each transition $e_i \to e_{i+1}$ in a closed walk of $\mathcal{T}(G_0, E_{\mathrm{new}})$ of weight $\le q$ by $e_i$ followed by a shortest $G_0$-path from $\mathrm{head}(e_i)$ to $\mathrm{tail}(e_{i+1})$ produces a nonempty closed walk in $G_0 \cup E_{\mathrm{new}}$ of length $\le q$.
4. Suppose $z \ne u$ in $(G, w)$ satisfied $\operatorname{dist}_G(z, u) > q$. In particular $\neg G.\mathrm{adj}\ z\ u$. By Part 1, $G' = \mathrm{transferGraph}\ G\ u\ z$ satisfies $\mathrm{QFree}\ G'\ q$. Restricting $G'$ and $w' = \mathrm{transferWeight}\ w\ u\ z$ to $V' := V \setminus \{u\}$ ($|V'| = |V| - 1 \ge 1$) preserves $\mathrm{QFree}$, keeps $w'(z) = w(z) + w(u) \ge 2 \ge 1$ and $w'(x) = w(x) \ge 1$ for all $x \in V' \setminus \{z\}$, preserves total weight $w'(V') = w(V) < M$ (`wSet_transfer_erase_eq`), and satisfies $\mathrm{wOutDeg}\ G'|_{V'}\ w'\ x = \mathrm{wOutDeg}\ G'\ w'\ x \ge \mathrm{wOutDeg}\ G\ w\ x \ge \delta$ for all $x \in V'$ (`wOutDeg_le_transfer`), contradicting minimality of $|V|$. $\blacksquare$

---

### 1.2 Shattering Local Walls 1 & 2 at $0 < \delta \le q + 2$ (All $q \ge 2$, Real Weights $w(v) \ge 1$)

Let us examine the two exact barriers identified in Study #124 §2.1 past $\delta = q + 1$:

- **Wall 1 (Backward-Ball Prefix Acyclicity):** In the induction on $(j, |X|)$ ($X = J_{j-1}(R)$, $\gamma = q - j + 1$), when $\mathrm{wSet}\ w\ (B_\gamma(c)) < \delta \le q + 2$ and $w(v) \ge 1$, we have $|B_\gamma(c)| \le q + 1$ instead of $|B_\gamma(c)| \le q$. Study #124 asked how to handle the case where a strict prefix $B_{h-1}(c)$ ($1 \le h \le \gamma$) loses its source by forming a chordless $(q+1)$-cycle $C_{q+1}$.
- **Wall 2 (Higher-Excess Trap Monotonicity & Overlap):** At $\delta \le q + 2$, a $(q+1)$- or $(q+2)$-vertex trap $T$ can have $\lambda_T := 2\delta - w(T) - w(O_G(T) \setminus T) \in (0, 2]$ even when $T$ contains a merged vertex $z$ of weight $w'(z) \ge 2$! Furthermore, distinct $(q+1)$- and $(q+2)$-traps inside $X$ can **overlap**.

We resolve **both** local walls completely and unconditionally for all $q \ge 2$ and all real weights $w(v) \ge 1$.

#### Lemma A.2a (`backBall_card_le_q_of_lt_succ_succ` — Wall 1 Shattered: Zero Cyclic Prefixes Exist at $\delta \le q + 2$!)
Let $q \ge 2$, $2 \le j \le q$, and $\gamma := q - j + 1 \in \{1, \dots, q - 1\}$. Let $X \subseteq V$ satisfy $\forall v \in X,\ \exists p \in X,\ G.\mathrm{adj}\ p\ v$ (every vertex of $X$ has an in-neighbor in $X$, enforced by peeling sources of $X \setminus R$ in Step 4 and handling seed-entry in Step 6a), and suppose $\mathrm{QFree}\ G\ q$. If $c \in X$ satisfies
$$|B_\gamma(c)| \le q + 1 \qquad \bigl(B_t(c) := \mathrm{backBall}\ (\mathrm{restrictOut}\ G\ X)\ c\ t\bigr),$$
then **every strict prefix satisfies $|B_{h-1}(c)| \le q$ for all $1 \le h \le \gamma$**, and consequently $G[B_{h-1}(c)]$ **always possesses at least one source $y \in B_{h-1}(c)$** by `BackwardSeparator.exists_source_of_card_le_q`!

**Proof.** Suppose toward a contradiction that $|B_{h-1}(c)| \ge q + 1$ for some $1 \le h \le \gamma$. Since $B_{h-1}(c) \subseteq B_h(c) \subseteq B_\gamma(c)$ and $|B_\gamma(c)| \le q + 1$, we must have
$$|B_{h-1}(c)| = |B_h(c)| = q + 1 \qquad \text{and} \qquad W_h(c) := B_h(c) \setminus B_{h-1}(c) = \varnothing.$$
By definition of `backBall (restrictOut G X)`, $W_h(c) = \varnothing$ means that every parent $p \in X$ of any vertex $v \in B_{h-1}(c)$ already belongs to $B_{h-1}(c)$. Since every $v \in B_{h-1}(c) \subseteq X$ has at least one parent $p \in X$, every $v \in B_{h-1}(c)$ has an in-neighbor inside $B_{h-1}(c)$; that is, $G[B_{h-1}(c)]$ has **no source**. By `LightCycleCharge.isDirCycleSet_of_no_source_card_le_succ` (since $\mathrm{QFree}\ G\ q$ and $1 \le |B_{h-1}(c)| = q + 1$), $G[B_{h-1}(c)]$ is a chordless directed $(q+1)$-cycle (`IsDirCycleSet G (B_{h-1}(c))`). In particular, every $v \in B_{h-1}(c)$ has a **unique** in-neighbor inside $B_{h-1}(c)$, and — because $B_{h-1}(c)$ is closed under parents in $X$ — a **unique** in-neighbor in all of $X$! Tracing unique parents backward from $c$ in $X$ for $0, 1, \dots, h - 1$ steps visits at most $(h - 1) + 1 = h$ vertices. Hence
$$q + 1 = |B_{h-1}(c)| \le h \le \gamma = q - j + 1 \le q - 1,$$
an immediate contradiction! $\blacksquare$

---

#### Definition A.2b (Higher-Excess Light Traps & Disjoint-Packing Charge $N_{\mathrm{pack}}$)
For $q \ge 1$, $\delta > 0$, $w : V \to \mathbb{R}$, and $T \subseteq V$, define:
1. **Trap deficit:** $\lambda_{G, w, \delta}(T) := 2\delta - w(T) - w(O_G(T) \setminus T) = 2\delta - w(T \cup O_G(T))$.
2. **`IsLightTrap2 G w q δ T`:**
   - $q + 1 \le |T| \le q + 2$;
   - $G[T]$ is **both sourceless and sink-free** ($\forall x \in T,\ (\exists p \in T,\ G.\mathrm{adj}\ p\ x) \land (\exists y \in T,\ G.\mathrm{adj}\ x\ y)$);
   - $\forall x \in T,\ \mathrm{wOutDeg}\ G\ w\ x \ge \delta$; and
   - $\lambda_{G, w, \delta}(T) > 0$.
3. **Disjoint-packing trap charge on $S \subseteq V$:**
   $$N_{\mathrm{pack}}(G, w, q, \delta, S) := \max\left\{\sum_{T \in \mathcal{P}} \lambda_{G, w, \delta}(T) \;:\; \mathcal{P} \subseteq \{T \subseteq S : \mathrm{IsLightTrap2}\ G\ w\ q\ \delta\ T\},\ \mathcal{P}\text{ pairwise disjoint}\right\}.$$

*Why disjoint packing is essential (Overlapping 2-Branch Trap Witness):* Fix any $q \ge 2$ and unweighted $d = q + 2$. Let $T_3 = \{0, 1, \dots, q, q + 1\}$ ($|T_3| = q + 2$) carry the $(q+1)$-cycle $0 \to 1 \to 2 \to \dots \to q \to 0$ together with the parallel 2-branch $0 \to (q + 1) \to (2 \bmod (q + 1))$, and attach a shared external boundary $B_0$ of size $q + 1$ so every vertex of $T_3$ has out-degree $d = q + 2$ inside $T_3 \cup B_0$ (`QFree(q)` holds since both cycles in $T_3$ have length $q + 1$). Then $T_3$ contains **three** light traps: the two $(q+1)$-cycles $T_1 = \{0, 1, 2, \dots, q\}$ (with $q + 1 \in O(0) \setminus T_1$, so $|T_1 \cup O(T_1)| = (q + 2) + (q + 1) = 2d - 1$, $\lambda_{T_1} = 1$), $T_2 = \{0, q + 1, 2, \dots, q\}$ ($\lambda_{T_2} = 1$), and their $(q+2)$-vertex union $T_3 = T_1 \cup T_2$ ($\lambda_{T_3} = 1$). For seed $R = T_3$ ($|R| = d$) at $j = 2$, the actual deficit is $2d - |J_2(R)| = 2d - (2d - 1) = 1$: the naive powerset sum overcharges to $\lambda_{T_1} + \lambda_{T_2} + \lambda_{T_3} = 3$, whereas $N_{\mathrm{pack}}(T_3) = 1$ is **exact** (`Suite 2`).

---

#### Lemma A.2c (Universal Union-Mass Monotonicity — All $\delta > 0$, Zero Common-Exit Hypothesis)
Let $u \ne z$ in $V$, $w : V \to \mathbb{R}$ with $w(v) \ge 0$, $G' := \mathrm{transferGraph}\ G\ u\ z$, and $w' := \mathrm{transferWeight}\ w\ u\ z$. For **every** subset $T \subseteq V \setminus \{u\}$:
$$w'\bigl(T \cup O_{G'}(T)\bigr) \;\ge\; w\bigl(T \cup O_G(T)\bigr), \qquad \text{hence} \qquad \lambda_{G', w', \delta}(T) \;\le\; \lambda_{G, w, \delta}(T) \quad \forall \delta \in \mathbb{R}.$$

**Proof.** Put $U := T \cup O_G(T)$ and $U' := T \cup O_{G'}(T)$.
- For every $x \notin \{u, z\}$: $u \notin T$ and `transferGraph` leaves incidences between $T$ and $x$ unchanged, so $x \in U' \iff x \in U$, and $w'(x) = w(x)$.
- Since $u \notin T$ and $u$ is isolated in $G'$, $u \notin U'$.
- Claim: **if $z \in U$ or $u \in U$, then $z \in U'$**. Indeed:
  - If $z \in T$, then $z \in U'$.
  - If $z \notin T$ and $z \in O_G(T)$, some $a \in T$ ($a \ne u$) satisfies $G.\mathrm{adj}\ a\ z$, whence $G'.\mathrm{adj}\ a\ z$ and $z \in U'$.
  - If $z \notin T$ and $u \in U$, then $u \in O_G(T)$ (as $u \notin T$), so some $a \in T$ ($a \notin \{u, z\}$) satisfies $G.\mathrm{adj}\ a\ u$, whence $G'.\mathrm{adj}\ a\ z$ by definition of `transferGraph`, and again $z \in U'$!

Since $w'(z) = w(z) + w(u)$ and $w \ge 0$, in every combination of $(z \in U, u \in U)$ the $\{u, z\}$-contribution to $w'(U')$ is at least that to $w(U)$: it is $w(z) + w(u)$ whenever $z \in U \lor u \in U$ (matching or exceeding $w(z)$, $w(u)$, or $w(z) + w(u)$), and $\ge 0$ when $z \notin U \land u \notin U$. Summing with $\sum_{x \notin \{u, z\}} w(x)\mathbf{1}_{x \in U}$ proves $w'(U') \ge w(U)$. $\blacksquare$

---

#### Lemma A.2d (Complete Case-B Exclusion & Disjoint-Packing Monotonicity at $0 < \delta \le q + 2$)
Let $q \ge 2$, $0 < \delta \le q + 2$, $\mathrm{QFree}\ G\ q$, $\forall v,\ w(v) \ge 1$, $u \ne z$, $S \subseteq V \setminus \{u\}$ with $\forall x \in S,\ \delta \le \mathrm{wOutDeg}\ G\ w\ x$, $G' = \mathrm{transferGraph}\ G\ u\ z$, and $w' = \mathrm{transferWeight}\ w\ u\ z$. Assume **either**:
- **(Subdigraph case — Steps 4 & 5):** `Subdigraph G' G` ($\forall a\ b,\ G'.\mathrm{adj}\ a\ b \to G.\mathrm{adj}\ a\ b$); **or**
- **(Two-step single-entry case — Step 8):** There exist $B \subseteq V$, $p \notin B$, and $y \in B \setminus \{u\}$ such that $u \in B$, $z \notin B$, $I_G(u) \subseteq B$, $\forall r \notin B,\ \forall b \in B,\ G.\mathrm{adj}\ r\ b \to r = p$, $G.\mathrm{adj}\ p\ y$, and $G.\mathrm{adj}\ y\ z$ (so $\mathrm{QFree}\ G'\ q$ holds by `BackwardSeparator.qFree_transfer_of_single_entry`).

Then:
1. **(Zero Case-B Traps):** Every $T \subseteq S$ satisfying $\mathrm{IsLightTrap2}\ G'\ w'\ q\ \delta\ T$ **already** satisfies $\mathrm{IsLightTrap2}\ G\ w\ q\ \delta\ T$ with $\lambda_{G', w', \delta}(T) \le \lambda_{G, w, \delta}(T)$.
2. **(Transfer Monotonicity of $N_{\mathrm{pack}}$):**
   $$N_{\mathrm{pack}}(G', w', q, \delta, S) \;\le\; N_{\mathrm{pack}}(G, w, q, \delta, S).$$

**Proof.** Part 2 follows immediately from Part 1: any pairwise-disjoint packing $\mathcal{P}$ of $G'$-light-traps inside $S$ is already a pairwise-disjoint packing of $G$-light-traps inside $S$ with termwise larger or equal $\lambda$.

To prove Part 1, let $T \subseteq S$ ($u \notin T$, $q + 1 \le |T| \le q + 2$) satisfy $\mathrm{IsLightTrap2}\ G'\ w'\ q\ \delta\ T$. Since $\forall x \in S,\ \delta \le \mathrm{wOutDeg}\ G\ w\ x$ and Lemma A.2c gives $\lambda_{G, w, \delta}(T) \ge \lambda_{G', w', \delta}(T) > 0$, it suffices to show that $G[T]$ is sourceless and sink-free in $G$:
- If every arc of $G'[T]$ already belongs to $G[T]$, then $G[T] = G'[T]$ is sourceless and sink-free. In the `Subdigraph G' G` case this always holds.
- Suppose therefore we are in the **two-step single-entry case** and $G'[T]$ uses at least one genuinely new arc $a \to z$ ($a, z \in T$, $a \in I_G(u) \subseteq B$, $\neg G.\mathrm{adj}\ a\ z$). We show $\lambda_{G', w', \delta}(T) \le 0$, contradicting $\lambda_{G', w', \delta}(T) > 0$:
  1. Let $R_z := \{v \in T : \text{reachable from } z \text{ in } G'[T]\}$. Notice $z \in R_z$. If $a \notin R_z$, then $R_z \subseteq T \setminus \{a\}$ has $1 \le |R_z| \le |T| - 1 \le q + 1$ and is closed under $G'[T]$-out-neighbors (hence sink-free in $G'[R_z]$); applying `isDirCycleSet_of_no_source_card_le_succ` to $(G')^{\mathrm{op}}[R_z]$ shows $|R_z| = q + 1$, so $T = R_z \sqcup \{a\}$, and sourcelessness of $G'[T]$ forces $a$ to have an in-neighbor $b \in R_z$, implying $a \in R_z$ after all. Thus $a \in R_z$, and a shortest directed path from $z$ to $a$ in $G'[T]$ followed by $a \to z$ forms a simple directed cycle $C = (z = t_1 \to t_2 \to \dots \to t_m \to t_1)$ in $G'[T]$ ending with the new arc $t_m = a \to z$.
  2. Since $\mathrm{QFree}\ G'\ q$ and $C \subseteq T$ is simple with $|T| \le q + 2$, the cycle length is $m \in \{q + 1, q + 2\}$, and every arc $t_i \to t_{i+1}$ ($1 \le i \le m - 1$) has tail $t_i \ne z$ or head $t_{i+1} \ne z$, hence **belongs to $G$**!
  3. Since $t_1 = z \notin B$ and $t_m = a \in B$, let $r \in \{2, \dots, m\}$ be the first index with $t_r \in B$. By uniqueness of the exterior entry tail into $B$, $t_{r-1} = p \notin B$. Concatenating $(z = t_1 \to \dots \to t_{r-1} = p)$ in $G$ with $p \to y \to z$ in $G$ gives a closed walk in $G$ of length $(r - 2) + 2 = r$. By $\mathrm{QFree}\ G\ q$, $r \ge q + 1$. Also $\neg G.\mathrm{adj}\ z\ y$ (since $q \ge 2$ forbids 2-cycles against $y \to z$), and $w'(z) = w(z) + w(u) \ge 2$ while $w'(x) \ge 1$ for all $x \ne u$. Put $B'_T := O_{G'}(T) \setminus T$, so $O_{G'}(z) \setminus T \subseteq B'_T$, $O_{G'}(p) \setminus T \subseteq B'_T$ when $p \in T$, and $\mathrm{wOutDeg}\ G'\ w'\ z \ge \delta$. Note $O_{G'}(z) \subseteq O_G(z)$ (no new arc leaves $z$), and for any $t_j \in C$ ($j \ge 2$), $G.\mathrm{adj}\ z\ t_j$ creates the $G$-walk $z \to t_j \to \dots \to t_{r-1} = p \to y \to z$ of length $(r - 1 - j) + 3 = r + 2 - j$, so $\mathrm{QFree}\ G\ q$ forces $r + 2 - j \ge q + 1$, i.e. **$j \le r + 1 - q$**!
  4. **Case 1 ($m = q + 1$):** Since $r \le m = q + 1$ and $r \ge q + 1$, we have $r = q + 1$, so $t_q = p \in C \subseteq T$, $t_{q+1} = a \in B$, and $j \le 2$, meaning **$O_G(z) \cap C = \{t_2\}$**! Moreover $y \notin C$: indeed $y \in B$ whereas $t_1, \dots, t_q \notin B$, and $y \ne a = t_{q+1}$ because $G.\mathrm{adj}\ y\ z$ whereas $\neg G.\mathrm{adj}\ a\ z$. Since $p = t_q \in T$ and $G'.\mathrm{adj}\ p\ y$ ($y \ne u$), we have $y \in T \cup B'_T$.
     - *Subcase 1a ($|T| = q + 1$, so $T = C$):* Then $y \notin T$, so $y \in B'_T$, and $\neg G.\mathrm{adj}\ z\ y \implies y \in B'_T \setminus O_{G'}(z)$. Since $O_{G'}(z) \subseteq \{t_2\} \cup (B'_T \setminus \{y\})$, we get $w'(t_2) + w'(B'_T) \ge \mathrm{wOutDeg}\ G'\ w'\ z + w'(y) \ge \delta + 1$. Meanwhile $w'(T) - w'(t_2) = w'(z) + \sum_{i=3}^{q+1} w'(t_i) \ge 2 + (q - 1) = q + 1$. Summing gives $w'(T) + w'(B'_T) \ge \delta + q + 2 \ge 2\delta \implies \lambda_{G', w', \delta}(T) \le 0$!
     - *Subcase 1b ($|T| = q + 2$, so $T = C \sqcup \{v_*\}$):*
       - If $y \ne v_*$, then $y \in B'_T \setminus O_{G'}(z)$ and $O_{G'}(z) \subseteq \{t_2, v_*\} \cup (B'_T \setminus \{y\})$, so $w'(t_2) + w'(v_*) + w'(B'_T) \ge \delta + 1$, while $w'(T) - w'(t_2) - w'(v_*) = w'(z) + \sum_{i=3}^{q+1} w'(t_i) \ge 2 + (q - 1) = q + 1$; summing gives $w'(T) + w'(B'_T) \ge \delta + q + 2 \ge 2\delta$.
       - If $y = v_* \in T$, then because $\neg G.\mathrm{adj}\ z\ y$, we STILL have $O_{G'}(z) \cap T = \{t_2\}$! Hence $w'(t_2) + w'(B'_T) \ge \mathrm{wOutDeg}\ G'\ w'\ z \ge \delta$, while $w'(T) - w'(t_2) = w'(z) + w'(v_*) + \sum_{i=3}^{q+1} w'(t_i) \ge 2 + 1 + (q - 1) = q + 2$; summing gives $w'(T) + w'(B'_T) \ge \delta + q + 2 \ge 2\delta$.
  5. **Case 2 ($m = q + 2$, so $|T| = q + 2$ and $T = C$):** Now $r \in \{q + 1, q + 2\}$ and $j \le r + 1 - q \le 3$, so $O_{G'}(z) \cap T \subseteq \{t_2, t_3\}$. Since $p = t_{r-1} \in C = T$ and $G'.\mathrm{adj}\ p\ y$, we have $y \in T \cup B'_T$.
     - *Subcase 2a ($y \notin T$):* Then $y \in B'_T \setminus O_{G'}(z)$, so $w'(t_2) + w'(t_3) + w'(B'_T) \ge \delta + 1$, while $w'(T) - w'(t_2) - w'(t_3) = w'(z) + \sum_{i=4}^{q+2} w'(t_i) \ge 2 + (q - 1) = q + 1$; summing gives $w'(T) + w'(B'_T) \ge \delta + q + 2 \ge 2\delta$.
     - *Subcase 2b ($y \in T = C$):* Since $y \in B$, $t_1, \dots, t_{r-1} \notin B$, and $y \ne t_{q+2} = a$ (as $G.\mathrm{adj}\ y\ z$ vs. $\neg G.\mathrm{adj}\ a\ z$), the **only** possible position for $y$ on $C$ is when $r = q + 1$ ($t_q = p$) and $y = t_{q+1}$! When $r = q + 1$, our index bound $j \le r + 1 - q = 2$ ALREADY forces $O_{G'}(z) \cap T = \{t_2\}$! (Equivalently, for $q \ge 3$, $z \to t_3 \to \dots \to t_q = p \to y \to z$ has length $q$, and for $q = 2$, $t_3 = t_{q+1} = y$ with $\neg G.\mathrm{adj}\ z\ y$.) Thus $w'(t_2) + w'(B'_T) \ge \delta$ and $w'(T) - w'(t_2) = w'(z) + \sum_{i=3}^{q+2} w'(t_i) \ge 2 + q = q + 2$, giving $w'(T) + w'(B'_T) \ge \delta + q + 2 \ge 2\delta$!

In every case $\lambda_{G', w', \delta}(T) \le 0$, completing the proof! $\blacksquare$

---

#### Theorem A.2e (Master Zero-Table Local Seed-Ball Inequality at $0 < \delta \le q + 2$ & All-$\delta$ Radius-2 Sink Lemma)
1. **(Master Local Seed-Ball Theorem at $\delta \le q + 2$):** Let $q \ge 2$, $0 < \delta \le q + 2$, $\mathrm{QFree}\ G\ q$, and $\forall v \in V,\ w(v) \ge 1$. For every $j \in \{1, \dots, q\}$ satisfying $j = 1 \lor \delta \le 2(q - j + 2)$, every $R \subseteq V$ with $\forall x \in J_{j-1}(R),\ \mathrm{wOutDeg}\ G\ w\ x \ge \delta$, and every $0 < s \le \min\{\delta,\ w(R)\}$:
   $$(j - 1)\delta + \min\{s,\ 2(q - j + 1)\} \;\le\; w(J_j(R)) + N_{\mathrm{pack}}(G, w, q, \delta, J_{j-1}(R)).$$
2. **(All-$\delta$ Radius-2 Sink Lemma — Removing the $2\gamma$ Cap at $j = 2$):** For **all $q \ge 1$** and **all $\delta > 0$** (without any upper bound on $\delta$!), if $R_0 \subseteq V$, $0 < s \le \min\{\delta, w(R_0)\}$, and $\forall x \in R_0,\ \mathrm{wOutDeg}\ G\ w\ x \ge \delta$, then either $w(J_2(R_0)) \ge \delta + s$, OR choosing a minimum-cardinality subset $R \subseteq R_0$ with $w(R) \ge s$ and peeling sources of $G[R]$ extracts a sourceless and sink-free subset $T \subseteq R$ ($|T| \ge q + 1$ when $\mathrm{QFree}\ G\ q$) satisfying $w(T \cup O_G(T)) \le w(J_2(R)) < \delta + s \le 2\delta$. In particular, for $0 < \delta \le q + 2$ at $j = 2$ (including **$q = 3, \delta \le 5$**, where $2(q - 2 + 1) = 4 < 5$!), the uncapped inequality holds:
   $$\delta + s \;\le\; w(J_2(R_0)) + N_{\mathrm{pack}}(G, w, q, \delta, R_0).$$

**Proof.**
*Part 2 first:* If $w(J_2(R_0)) < \delta + s$, choose $R \subseteq R_0$ of minimum cardinality with $w(R) \ge s$. If $G[R]$ had a sink $u \in R$, then $O_G(u) \cap R = \varnothing$, so $R \sqcup O_G(u) \subseteq J_2(R) \subseteq J_2(R_0)$, giving $w(J_2(R_0)) \ge w(R) + w(O_G(u)) \ge s + \delta$, a contradiction. Hence $G[R]$ has no sink. Iteratively deleting sources from $R$ preserves sink-freeness of the remaining induced subdigraph and cannot empty $R$ (as a 1-vertex loopless digraph is a sink), terminating at a nonempty sourceless and sink-free subset $T \subseteq R \subseteq R_0$ with $T \cup O_G(T) \subseteq J_2(R)$. Moreover, when $0 < \delta \le q + 2$ and $\forall v,\ w(v) \ge 1$, minimality of $|R|$ implies that for any $v \in R$, $|R| - 1 = |R \setminus \{v\}| \le w(R \setminus \{v\}) < s \le \delta \le q + 2$, so $|R| - 1 \le q + 1$, i.e. $|T| \le |R| \le q + 2$. Since $G[T]$ is sourceless and $\mathrm{QFree}\ G\ q$, `exists_source_of_card_le_q` gives $|T| \ge q + 1$. Thus $T$ satisfies `IsLightTrap2 G w q δ T` with $\lambda_T = 2\delta - w(T \cup O_G(T)) \ge (\delta + s) - w(J_2(R_0))$, proving $\delta + s \le w(J_2(R_0)) + N_{\mathrm{pack}}(G, w, q, \delta, R_0)$ for all $q \ge 2$.

*Part 1 (Induction on $j$, and for fixed $j \ge 3$ strong induction on $|X|$, $X := J_{j-1}(R)$):*
- **$j = 1$:** $\min\{s, 2q\} \le s \le w(R) = w(J_1(R)) \le w(J_1(R)) + N_{\mathrm{pack}}(G, w, q, \delta, \varnothing)$.
- **$j = 2$:** Already proved in Part 2 in stronger uncapped form.
- **$j \ge 3$ (so $\gamma = q - j + 1 \in \{1, \dots, q - 2\}$ and $\delta \le 2(\gamma + 1)$):** Follow the 8-step structure of `LightCycleCharge.realWeighted_local_seedBall_subdiagonal_allQ`, replacing `lightCharge` with $N_{\mathrm{pack}}$:
  - *Step 1 (Shrink $R$):* Replace $R$ by a minimum-cardinality subset $R' \subseteq R$ with $w(R') \ge s$; as shown above, $|R'| \le q + 2$, $J_k(R') \subseteq J_k(R)$, and $N_{\mathrm{pack}}$ is monotone in $S$.
  - *Steps 2–5 (Zero exit from $X$, nonseed source deletion, unique-parent transfer):* Identical to `LightCycleCharge`, using Lemma A.2d (`Subdigraph G' G` case) in place of `lightCharge_transfer_le`.
  - *Step 6 (Center $c \in X$ with an exit into $Y \setminus X$; seed-source reduction):*
    - *6a ($R$ contains a source $r_0$ of $G[X]$):* Exactly as in `LightCycleCharge` Step 6a, peeling $r_0$ (when $w(R \setminus \{r_0\}) > 0$) or stepping from $O_G(r_0)$ (when $R = \{r_0\}$) closes by induction on $|X|$ or $j - 1$. Hence in Step 6b every vertex of $R$ — and therefore every vertex of $X$ — has an in-neighbor in $X$.
    - *6b(ii) (No arc from $X \setminus R$ enters $R$, so $G[R]$ is sourceless and $q + 1 \le |R| \le q + 2$):* Let $B_{\mathrm{ext}} := O_G(R) \setminus R \subseteq J_2(R) \setminus R$. Notice $J_{j-2}(B_{\mathrm{ext}}) \subseteq J_{j-1}(R) = X \setminus R$ (by induction on radius, since no vertex of $X \setminus R$ has an arc into $R$), whence $R \cap J_{j-1}(B_{\mathrm{ext}}) = \varnothing$ as well.
      - If $w(B_{\mathrm{ext}}) \ge \delta$: applying the $(j - 1)$-induction hypothesis to seed $B_{\mathrm{ext}}$ with $s' = \delta$ (using $\min\{\delta, 2(\gamma + 1)\} = \delta$ from $\delta \le 2(q - j + 2)$) gives $(j - 2)\delta + \delta \le w(J_{j-1}(B_{\mathrm{ext}})) + N_{\mathrm{pack}}(G, w, q, \delta, J_{j-2}(B_{\mathrm{ext}}))$. Adding $s \le w(R)$ and using $R \sqcup J_{j-1}(B_{\mathrm{ext}}) \subseteq J_j(R)$ and $J_{j-2}(B_{\mathrm{ext}}) \subseteq X$ yields $(j - 1)\delta + s \le w(J_j(R)) + N_{\mathrm{pack}}(G, w, q, \delta, X)$.
      - If $G[R]$ has a sink $u \in R$: then $O_G(u) \subseteq B_{\mathrm{ext}}$, so $w(B_{\mathrm{ext}}) \ge \mathrm{wOutDeg}\ G\ w\ u \ge \delta$, reducing to the previous case.
      - If $G[R]$ is sink-free and $B_{\mathrm{ext}} = \varnothing$: then $X = Y = R$ is a sourceless, sink-free `QFree(q)` digraph on $|R| \in \{q + 1, q + 2\}$ vertices of weighted out-degree $\ge \delta$. If $|R| = q + 1$, `isDirCycleSet_of_no_source_card_le_succ` shows $G[R]$ is a chordless $(q+1)$-cycle, so every vertex has weight $\ge \delta$ and $w(R) \ge (q + 1)\delta \ge (j - 1)\delta + s$. If $|R| = q + 2$, either:
        (a) $G[R]$ has a Hamiltonian $(q+2)$-cycle $(0 \to 1 \to \dots \to q + 1 \to 0)$, on which the only `QFree(q)` chords are step-2 arcs $a \to a + 2$; no two step-2 chords can have non-adjacent skipped vertices $a + 1, b + 1$ on $\mathbb{Z}_{q+2}$ (else taking both chords skips two vertices and forms a $q$-cycle), so at most two adjacent vertices on $\mathbb{Z}_{q+2}$ have out-degree $2$ and at least $q$ vertices have unique out-neighbor $x + 1$ (all $q$ distinct, each of weight $\ge \delta$), giving $w(R) \ge q\delta + 2 \ge (j - 1)\delta + \min\{s, 2\gamma\}$; or
        (b) $G[R]$ has no $(q+2)$-cycle, so $R = C_{q+1} \sqcup \{v_*\}$ where $C_{q+1}$ is a chordless $(q+1)$-cycle; for any $j_0 \in O_C(v_*)$, `QFree(q)` permits only $i_0 = j_0 - 2 \pmod{q+1}$ on $C_{q+1}$ to send an arc to $v_*$, so at least $q$ vertices on $C_{q+1}$ have unique out-neighbor $i + 1$ in $G[R]$, again giving $w(R) \ge q\delta + 2 \ge (j - 1)\delta + \min\{s, 2\gamma\}$.
      - If $G[R]$ is sink-free and $0 < w(B_{\mathrm{ext}}) < \delta$: since $w(B_{\mathrm{ext}}) < \delta \le 2(\gamma + 1)$, applying the $(j - 1)$-induction hypothesis to $B_{\mathrm{ext}}$ with $s' := w(B_{\mathrm{ext}})$ gives
        $$(j - 2)\delta + w(B_{\mathrm{ext}}) \;\le\; w(J_{j-1}(B_{\mathrm{ext}})) + N_{\mathrm{pack}}(G, w, q, \delta, J_{j-2}(B_{\mathrm{ext}})).$$
        Since $\delta + s \le 2\delta \le w(R) + w(B_{\mathrm{ext}}) + \max\{0, \lambda_R\}$, $R \cap J_{j-1}(B_{\mathrm{ext}}) = \varnothing$, and $R \cap J_{j-2}(B_{\mathrm{ext}}) = \varnothing$ (so appending $R$ when $\lambda_R > 0$ to any disjoint trap packing in $J_{j-2}(B_{\mathrm{ext}})$ gives a valid disjoint trap packing in $X$), we obtain $\max\{0, \lambda_R\} + N_{\mathrm{pack}}(G, w, q, \delta, J_{j-2}(B_{\mathrm{ext}})) \le N_{\mathrm{pack}}(G, w, q, \delta, X)$ and hence $(j - 1)\delta + s \le w(J_j(R)) + N_{\mathrm{pack}}(G, w, q, \delta, X)$.
  - *Steps 7 & 8 (Heavy backward ball $w(B_\gamma(c)) \ge \delta$ vs. light backward ball $w(B_\gamma(c)) < \delta$):*
    - If $w(B_\gamma(c)) \ge \delta$, `LightCycleCharge` Step 7 closes immediately with $2\gamma$ via `BackwardSeparator` disjointness (unchanged!).
    - If $w(B_\gamma(c)) < \delta \le q + 2$, then $|B_\gamma(c)| \le q + 1$. By the pigeonhole step in `BackwardSeparator`, some layer $1 \le h \le \gamma$ has $|W_h(c)| \le 1$ (`W_h = ∅` is impossible as proved in Lemma A.2a, so $W_h(c) = \{p\}$!). By **Lemma A.2a**, $|B_{h-1}(c)| \le q$, so $G[B_{h-1}(c)]$ has a source $y \in B_{h-1}(c)$ (`y \ne c`), which cannot be in $R$ (by Step 6b(i) exclusion of $B_\gamma(c) \cap R = \varnothing$), hence $p \to y$, and picking an exit $z \in O_G(y) \setminus B_{h-1}(c)$ ($z \ne p$ by no-digon $q \ge 2$) and first interior child $u \in B_{h-1}(c)$ along $y \leadsto c$ gives the exact two-step single-entry hypotheses of **Lemma A.2d**, reducing $|X'|$ strictly while preserving $\mathrm{QFree}\ G'\ q$ and $N_{\mathrm{pack}}(G', w', q, \delta, X') \le N_{\mathrm{pack}}(G, w, q, \delta, X)$! $\blacksquare$

---

### 1.3 Zero-Table Trap-Free Second-Subdiagonal Theorem & Exact Global Obstructions at $d = q + 2$

#### Theorem A.3 (Zero-Table Trap-Free Second-Subdiagonal Order Theorem)
Let $q \ge 1$, $0 < \delta \le q + 2$, and let $G$ be a nonempty `QFree G q` digraph with vertex weights $w : V \to \mathbb{R}$ satisfying $w(v) \ge 1$ and $\mathrm{wOutDeg}\ G\ w\ v \ge \delta$ for all $v \in V$, with total mass $W := w(V)$.
1. **($q \in \{1, 2\}$ — Unconditional All-$\delta$):** For $q = 1$, $W \ge 2\delta + 1 > \delta + 1$ holds for all $\delta > 0$; for $q = 2$, `QFree G 2` forbids 2-cycles, so $O_G(v) \cap I_G(v) = \varnothing$ for every $v \in V$, and summing $w(v)[w(v) + w(O_G(v)) + w(I_G(v))] \le w(v) W$ over $v \in V$ gives $\sum w(v)^2 + 2\delta W \le W^2$, i.e. $W \ge 2\delta + \frac{\sum w(v)^2}{W} \ge 2\delta + 1$ for all $\delta > 0$.
2. **(All Even $q = 2k \ge 2$ and $q = 3$, Trap-Free at $0 < \delta \le q + 2$):** Assume $N_{\mathrm{pack}}(G, w, q, \delta, V) = 0$. For every $x \in V$, put $H_r(x) := \{x\} \sqcup J_r(O_G(x))$ and $I_r(x) := \{y \in V : x \in H_r(y)\}$, so $H_k(x) \cap I_l(x) = \{x\}$ whenever $k + l = q$, and double counting gives $\sum_{x \in V} w(x) w(I_l(x)) = \sum_{y \in V} w(y) w(H_l(y))$:
   - For $q = 3$ ($k = 1, l = 2$, $0 < \delta \le 5$): $w(H_1(x)) \ge w(x) + \delta$, and Theorem A.2e Part 2 applied to $R_0 = O_G(y)$ ($s = \delta$) gives $w(H_2(y)) \ge w(y) + 2\delta$; summing $\sum_x w(x)[w(H_1(x)) + w(I_2(x)) - w(x)] \le W^2$ yields $W \ge 3\delta + \frac{\sum w(x)^2}{W} \ge 3\delta + 1$.
   - For even $q = 2k \ge 4$ ($l = k$, $0 < \delta \le 2k + 2$): at $j = k$ on $R_0 = O_G(x)$ ($s = \delta$), both $\delta \le 2(q - k + 2) = 2k + 4$ and $2(q - k + 1) = 2k + 2 \ge \delta$ hold, so Theorem A.2e Part 1 gives $w(H_k(x)) \ge w(x) + k\delta$, and double counting yields $W \ge q\delta + \frac{\sum w(x)^2}{W} \ge q\delta + 1$.
3. **(Odd $q = 2k - 1 \ge 5$, Trap-Free at $0 < \delta \le q + 2$):** Taking $k_{\mathrm{fwd}} = k - 1$ ($2\gamma = 2k + 2 > \delta$) and $l = k$ ($\delta \le q + 2 = 2k + 1 < 2k + 2 = 2(q - k + 2)$, cap $2(q - k + 1) = q + 1$), Theorem A.2e Part 1 gives $w(H_{k-1}(x)) \ge w(x) + (k - 1)\delta$ and $w(H_k(y)) \ge w(y) + (k - 1)\delta + \min\{\delta, q + 1\}$, whence double counting yields $W \ge (q - 1)\delta + \min\{\delta, q + 1\} + \frac{\sum w(x)^2}{W}$ (in particular $n \ge q(q + 2)$ for unweighted $d = q + 2$). $\blacksquare$

---

#### Exact Global Obstructions Preventing Unconditional $d = q + 2$ via Out-Module Reduction & Astra #123 §3 Global Trap Accounting

Why did `IsOutPrime` eliminate light traps globally at $\delta \le q + 1$, whereas at $\delta = q + 2$ the local theorem (Theorem A.2e) does **not** automatically lift to an unconditional trap-eliminating global bound? Three exact structural obstructions emerge at $\delta = q + 2$:

1. **Global Wall A (`IsOutPrime` Failure & Loss of $T \cap J_{q-k+1}(B_T) = \varnothing$ via External 2-Chords):**
   - At $\delta = q + 1$ with unit weights $w \equiv 1$, any light $(q+1)$-cycle $T$ (`|T| = q + 1`) requires each $x \in T$ to have at least $q$ boundary neighbors in $B_T := O_G(T) \setminus T$, while $\lambda_T = 2(q + 1) - (q + 1) - |B_T| = q + 1 - |B_T| > 0$ forces $|B_T| = q = |O_G(x) \cap B_T|$ for every $x \in T$, making $T$ an **out-module** (`IsOutModule G T`) and eliminating it in one step on out-prime digraphs (`IsOutPrime`).
   - **At $d = q + 2$, that rigidity breaks by 1 vertex:** on a unit-weight $(q+1)$-cycle $T$, each $x \in T$ needs $q + 1$ neighbors in $B_T$, while $\lambda_T = 2(q + 2) - (q + 1) - |B_T| = q + 3 - |B_T| > 0$ permits **$|B_T| = q + 2$** (each $x \in T$ omitting a single vertex of $B_T$). Then $T$ is **not** an out-module, and an external 2-chord $y_1 \to z \to (y_1 + 2)$ ($z \in B_T$) has closed-walk length $q + 1 > q$, breaking $T \cap J_2(B_T) = \varnothing$.
   - **Explicit 9-Vertex Verified Witness (`q = 3, d = 5`, `Suite 2`):** On $V = \{0, \dots, 8\}$ with $T = \{0, 1, 2, 3\}$, $B_T = \{4, 5, 6, 7, 8\}$, set
     $$O(0) = \{1, 4, 5, 6, 7\},\quad O(1) = \{2, 4, 5, 6, 8\},\quad O(2) = \{3, 5, 6, 7, 8\},\quad O(3) = \{0, 5, 6, 7, 8\},\quad O(4) = \{2\}.$$
     Because both $2$ and $3$ omit $4$, neither $2 \to 4 \to 2$ ($2$-cycle) nor $3 \to 4 \to 2 \to 3$ ($3$-cycle) exists; the shortest cycles through $4 \to 2$ are $0 \to 4 \to 2 \to 3 \to 0$ (length $4$) and $1 \to 4 \to 2 \to 3 \to 0 \to 1$ (length $5$), so `QFree(3)` holds. Every subset $M \subseteq \{0, 1, 2, 3, 4\}$ of size $\ge 2$ fails `IsOutModule`, yet $\lambda_T = 2 \cdot 5 - (4 + 5) = 1 > 0$ and $T \cap J_2(B_T) = \{2\} \ne \varnothing$!
2. **Global Wall B (Cross-Root Overlapping Trap Selection):** In the 2-branch cluster $T_3 = T_1 \cup T_2$ (Definition A.2b), $N_{\mathrm{pack}}(H_{k-1}(x))$ selects at most **one** trap per root $x$, avoiding double counting at a single root; however, distinct external roots $x_1, x_2$ entering different branches can satisfy $H_{k-1}(x_1) \supseteq T_1$ (without $T_2$) and $H_{k-1}(x_2) \supseteq T_2$ (without $T_1$), charging overlapping traps $T_1$ and $T_2$ across different terms of $\sum_{x \in V} w(x) w(H_k(x))$.
3. **Global Wall C (Odd-$q$ Parity Cap & What Further Breaks at $\delta = q + 3$):** For odd $q = 2k - 1 \ge 5$ at $j = l = k$, $2\gamma_l = q + 1 < q + 2$. And at $\delta = q + 3$ ($|B_\gamma(c)| \le q + 2$), **even Local Wall 1 breaks**: a strict prefix $B_{h-1}(c)$ of size $q + 1$ with singleton layer $W_h(c) = \{p\}$ ($|B_h(c)| = q + 2$) can be a chordless $(q+1)$-cycle entered at a single vertex from $p$, losing `exists_source` inside $G[B_{h-1}(c)]$!

---

### 1.4 Track A(b): Three Explicit Counterexample Families Blocking $k = 2$ Separator Surgery & Super-Diagonal Local Slopes

Study #124 asked whether multi-gate backward-separator surgery ($|W_h| \le 2$, where $|W_h| \ge 3$ for $1 \le h \le \gamma$ would force $|B_\gamma| \ge 1 + 3\gamma$) can push the local seed-ball engine to a linear super-diagonal slope $d \le c q$ ($c > 1$). We answer this definitively by exhibiting **three explicit counterexample families** — starting with an infinite **completely trap-free** `QFree(3)` family where the local seed-ball inequality $(j - 1)d + d \le |J_j(R)|$ itself is **FALSE**!

#### Theorem A.4 (Explicit Obstructions to $k = 2$ Backward-Separator Surgery & Super-Diagonal Local Seed-Ball Bounds)

1. **(Family 1 — Infinite Trap-Free `QFree(3)` Radius-3 Failure Family $\mathcal{G}_{3, r}$ & 16-Vertex Irreducible Counterexample $G^*$):**
   For every integer $r \ge 2$, set $d := 3r \ge 6$ and $m := 3r + 1$, and construct $\mathcal{G}_{3, r}$ on $V = R_m \sqcup L_m \sqcup L_3$ ($R_m \cong \mathbb{Z}_m$, $L_m \cong \mathbb{Z}_m$, $|L_3| = 2r - 1$, total order $|V| = 8r + 1$) with arcs:
   - $R_m \to R_m$ with cyclic steps $\{1, \dots, r\}$ and $R_m \to L_m$ with cyclic steps $\{1, \dots, 2r\}$ (every $v \in R_m$ has out-degree $r + 2r = 3r = d$);
   - $L_m \to R_m$ with cyclic step $\{0\}$, $L_m \to L_m$ with cyclic steps $\{1, \dots, r\}$, and $L_m \to L_3$ complete of size $2r - 1$ (every $v \in L_m$ has out-degree $1 + r + (2r - 1) = 3r = d$).
   Then:
   - **`QFree(\mathcal{G}_{3, r}, 3)` holds for all $r \ge 2$:** $L_3$ consists of sinks, so any nonempty closed walk lies in $R_m \sqcup L_m$. Each internal step ($R_m \to R_m$ or $L_m \to L_m$) advances the $\mathbb{Z}_m$-coordinate by $\in [1, r]$, each $R_m \to L_m$ crossing advances by $\in [1, 2r]$, and each $L_m \to R_m$ return advances by $0$. Any closed walk of length $\ell \in \{1, 2, 3\}$ uses $k \in \{0, 1\}$ round-trips $R_m \to L_m \to R_m$, so its total positive $\mathbb{Z}_m$-displacement is at least $1$ and at most $2kr + r(\ell - 2k) = r\ell \le 3r < 3r + 1 = m$, hence cannot equal $0 \pmod m$!
   - **Arbitrarily Large Deficit at $j = 3 \le q = 3$:** Taking seed $R = \{0, 1, \dots, 3r - 1\} \subset R_m$ ($|R| = d = 3r$), we have $X = J_2(R) = R_m \sqcup L_m$ ($|X| = 6r + 2$, every vertex in $X$ has out-degree $d$), and $Y = J_3(R) = V$ has size
     $$|J_3(R)| = 8r + 1 \;<\; 9r = 3d, \qquad \text{deficit } 3d - |J_3(R)| = r - 1 \xrightarrow{r \to \infty} +\infty!$$
   - **Zero Light Traps of ANY Size at $r = 2$ ($d = 6$) & 16-Vertex Support-Minimal Irreducible Counterexample $(G^*, w^*, R^*)$:** At $r = 2$ ($d = 6$, $|X| = 14$, $|Y| = 17 < 18$), exhaustive inspection over all $2^{14}$ subsets of $X$ (`Suite 3`) confirms that **every** nonempty sourceless, sink-free subset $T \subseteq X$ satisfies $|T \cup O(T)| \ge 14 > 12 = 2d$ (so $N_{\mathrm{pack}}(X) = 0$ even if traps of arbitrary size $|T| \le 14$ were permitted!). Applying the single legal transfer $u = 6 \mapsto z = 7$ ($R_7$-nonseed $6$ into $L_7$-vertex $7$) and deleting isolated vertex $6$ produces a **16-vertex weighted `QFree(3)` instance** $(G^*, w^*, R^*)$ ($w^* \ge 1$, $w^*(R^*) = 6$, $|X^*| = 13$, $\forall x \in X^*,\ \mathrm{wOutDeg}\ G^*\ w^*\ x \ge 6$, $w^*(J_3(R^*)) = 17 < 18$, minimum sourceless/sink-free union mass $14 > 12$) for which **zero single-vertex transfers $(u, z)$ preserve `QFree(3)` while reducing $|X^*|$**!

2. **(Family 2 — Split-Gate Cross-Return Gadget for $|W_3| = 2$, All $q \ge 4$):**
   Even when a local bound holds, why does $|W_h| = 2$ fail the `BackwardSeparator` gate step? For any $q \ge 4$, define the gadget on $B_0 = \{c\}$, $W_1 = \{u_0\}$, $W_2 = \{y_1, y_2\}$, $W_3 = \{p_1, p_2\}$ (`|W_3| = 2`!), external exits $z_1, z_2 \notin X$, with arcs $u_0 \to c$, $y_1 \to \{u_0, z_1\}$, $y_2 \to \{u_0, z_2\}$, $p_1 \to y_1$, $p_2 \to y_2$, plus two vertex-disjoint directed paths $z_1 \leadsto p_2$ and $z_2 \leadsto p_1$ inside $X \setminus B_3$ each of length $q - 3$.
   - The unique directed cycle in $G$ is $z_1 \leadsto p_2 \to y_2 \to z_2 \leadsto p_1 \to y_1 \to z_1$ of length $2(q - 1) > q$, so **$\mathrm{QFree}\ G\ q$ holds**.
   - The sources of $G[B_2]$ are $\{y_1, y_2\}$ with unique respective exits $z_1, z_2 \notin B_2$ and common child $u_0 \in W_1$. Yet transferring $u_0 \mapsto z_1$ adds $y_2 \to z_1$ and closes the **$(q-1)$-cycle** $z_1 \leadsto p_2 \to y_2 \to z_1$, while transferring $u_0 \mapsto z_2$ adds $y_1 \to z_2$ and closes the **$(q-1)$-cycle** $z_2 \leadsto p_1 \to y_1 \to z_2$! (In Theorem A.1 Part 2's language: $z_1$ is 2-step certified from gate $p_1$ via $p_1 \to y_1 \to z_1$, NOT from gate $p_2$, and $z_2$ is certified from $p_2$, NOT from $p_1$!)

3. **(Family 3 — Nonseed Twin-Parent Forward-Depth Jump Gadget for $|W_3| = 2$, $q = 4$):**
   Even when `transferGraph G u z` **does** preserve `QFree(q)` across a 2-vertex separator, `BackwardSeparator.seedBall_transfer_subset` ($J_{j-1}^{G'}(R) \subseteq J_{j-1}^G(R) \setminus \{u\}$) fails whenever the source $y \in B_{h-1} \setminus R$ has **two parents $p_1, p_2 \in W_h$**! On 8 vertices $\{0, \dots, 7\}$ at $q = 4, j = 4$ ($R = \{0, 1\}$, $X = J_3(R) = \{0, 1, 2, 3, 4, 5, 6\}$, $Y = J_4(R) = \{0, \dots, 7\}$) with arcs $1 \to \{2, 3, 4\}$, $2 \to 5$, $3 \to 6$, $4 \to 6$, $5 \to 0$, $6 \to \{5, 7\}$:
   - $G$ is a DAG (`QFree(4)`), and $y = 6 \in X \setminus R$ has **twin parents** $\{3, 4\} \subseteq W_3(0)$, so $y = 6$ is immune to Step 5 unique-parent contraction!
   - Transferring $u_0 = 5 \mapsto z = 7 \in O(6) \setminus X$ preserves `QFree(4)`, deletes $5$ from $X$, **but rewires $2 \to 5$ (at forward depth $1$ from $R$) to $2 \to 7$, pulling $z = 7$ from forward depth $3$ ($Y \setminus X$) down to forward depth $2$ ($X'$)**, so $|X'| = 7 = |X|$ (progress stalls!). $\blacksquare$

---

## Part II — Track B (`Fusion D`): Dense `CH(3)` via Positive-Support Inhomogeneous Schur Rewards & 3-Block Closure

### 2.1 Sovereign Inhomogeneous Schur Engine, Chain-1/Chain-2 Diagonal Conjugacy, & Constructive Kac–Poisson `DPCG` Duality

We work in the exact matrix framework of `DATG.Core.StationaryQuadratic`, `DATG.Core.SignedSupport`, and `DATG.Core.SchurMonotonicity`. Let $D = (V, A)$ be a strongly connected digraph (`A_{ij} ∈ {0, 1}`), $q > 0$, and suppose $M := I + q A$ (`loadMatrix A q`) admits a strictly positive load vector $x > 0$ with $M x = \mathbf{1}$. Recall:
- $\sigma := \sum_{i \in V} x_i$, $s_i := (A x)_i = \frac{1 - x_i}{q} > 0$, $t_i := (A^\top x)_i$, $r_i := \sigma - x_i - s_i - t_i$, and $(x_i + q s_i = 1) \implies r_i - (q - 2) s_i$... specifically at **$q = 3$**:
  $$x_i + 3 s_i = 1 \implies g^{(L)}_i := r_i - s_i = (\sigma - 1) - (t_i - s_i) = (\sigma - 1) - \mathrm{incomingGap}\ A\ x\ i.$$
- **Chain 1 (`weightBiasedMarkov`):** $P_{ij} := \frac{A_{ij} x_j}{s_i}$ ($P \mathbf{1} = \mathbf{1}$), with column reward $g^{(P)}_i := \frac{g^{(L)}_i}{s_i} = \frac{r_i - s_i}{s_i}$.
- **Chain 2 (`secondMarkov`):** $L_{ij} := M_{ij} x_j = \delta_{ij} x_i + q A_{ij} x_j$ ($L \mathbf{1} = \mathbf{1}$), with stationary probability $m > 0$ ($L^\top m = m$, $\sum_i m_i = 1$, `dualProb`), dual potential $h_i := \frac{m_i}{x_i}$ ($M^\top m = h$), and stationary quadratic $C := \sum_{i \in V} \frac{m_i^2}{x_i} = m^\top M m$.

#### Theorem B.1 (Inhomogeneous Schur-Reward Engine, Chain-1/Chain-2 Conjugacy, Reward Tower, & Constructive Kac–Poisson Potential)
Let $P$ be any irreducible row-stochastic matrix on a finite nonempty type $V$ with unique stationary probability $\pi > 0$ ($P \mathbf{1} = \mathbf{1}$, $P^\top \pi = \pi$), let $g : V \to \mathbb{R}$ be any column reward, and let $S \subseteq V$ be nonempty with complement $I := S^c$. By `StationaryQuadratic.isInvNonneg_one_sub_principalSub_compl`, $N := (I_{II} - P_{II})^{-1} \ge 0$ exists. Define
$$T_S := P_{SS} + P_{SI} N P_{IS} = \mathrm{schurTraceChain}\ P\ S, \qquad \widehat{g}_S := g_S + P_{SI} N g_I.$$

1. **(Inhomogeneous Stationary Conservation):** $T_S \mathbf{1}_S = \mathbf{1}_S$, $\pi_S^\top T_S = \pi_S^\top$, and for every potential $h_S \in \mathbb{R}^S$:
   $$\pi^\top g \;=\; \pi_S^\top \widehat{g}_S \;=\; \pi_S^\top \bigl(\widehat{g}_S + (I_{SS} - T_S) h_S\bigr).$$
2. **(Exact Chain-1 / Chain-2 Diagonal Conjugacy):** For $L_{ij} = \delta_{ij} x_i + q A_{ij} x_j$ and $P_{ij} = \frac{A_{ij} x_j}{s_i}$ ($M x = \mathbf{1}, x > 0, s_i > 0$):
   - $I - L = q \operatorname{diag}(s)(I - P)$, hence $\pi_i = \frac{m_i s_i}{\sum_{k \in V} m_k s_k}$ satisfies $P^\top \pi = \pi$;
   - $(I_{II} - L_{II})^{-1} = q^{-1} (I_{II} - P_{II})^{-1} \operatorname{diag}(s_I)^{-1}$ and $I_{SS} - T^{(L)}_S = q \operatorname{diag}(s_S)(I_{SS} - T^{(P)}_S)$;
   - For any rewards related by $g^{(L)} = \operatorname{diag}(s) g^{(P)}$, the Schur-eliminated rewards satisfy **exact diagonal scaling**:
     $$\widehat{g}^{(L)}_S \;=\; \operatorname{diag}(s_S)\,\widehat{g}^{(P)}_S, \qquad \text{and at } q = 3:\quad \pi^\top g^{(P)} = \frac{m^\top g^{(L)}}{\sum_k m_k s_k} = \frac{\mathcal{S}_D(x) / \Lambda}{\sum_k m_k s_k}.$$
3. **(Crabtree–Haynsworth Iterated Reward Tower Law):** For $\varnothing \ne K \subseteq S \subseteq V$, eliminating $S \setminus K$ from $(T_S, \widehat{g}_S)$ produces $(T_K, \widehat{g}_K)$ identically.
4. **(Cut-Separator Branch Additivity):** If $S^c = A \sqcup B$ with $P_{AB} = 0$ and $P_{BA} = 0$, then
   $$\widehat{g}_S \;=\; g_S + P_{SA}(I_{AA} - P_{AA})^{-1} g_A + P_{SB}(I_{BB} - P_{BB})^{-1} g_B.$$
5. **(Constructive Pinned M-Matrix Kac–Poisson Potential & `DPCG` Minimax Equivalence):** Fix any anchor vertex $s_0 \in S$ and put $S' := S \setminus \{s_0\}$. Since $T_S$ is row-stochastic with $\pi_S > 0$ and $\pi_S^\top T_S = \pi_S^\top$, $N_{S'} := (I_{S'S'} - (T_S)_{S'S'})^{-1} \ge 0$ exists. Define
   $$\tau_{s_0} := (T_S)_{s_0, S'} N_{S'} \mathbf{1}_{S'} \ge 0, \qquad c := \frac{(\widehat{g}_S)_{s_0} + (T_S)_{s_0, S'} N_{S'} (\widehat{g}_S)_{S'}}{1 + \tau_{s_0}},$$
   and define $h_S \in \mathbb{R}^S$ by $h_S(s_0) := 0$ and $h_{S'} := N_{S'}(c \mathbf{1}_{S'} - (\widehat{g}_S)_{S'})$. Then:
   $$\widehat{g}_S + (I_{SS} - T_S) h_S \;=\; c \mathbf{1}_S, \qquad 1 + \tau_{s_0} \;=\; \frac{\pi(S)}{\pi_{s_0}}, \qquad c \;=\; \frac{\pi^\top g}{\pi(S)}.$$
   In particular, $\pi^\top g \ge 0 \iff \exists h_S \in \mathbb{R}^S,\ \widehat{g}_S + (I_{SS} - T_S) h_S \ge 0$ entrywise (and similarly with $>$).

**Proof of Theorem B.1.**
1. From $\pi^\top P = \pi^\top$ we have $\pi_I^\top = \pi_S^\top P_{SI} + \pi_I^\top P_{II} \implies \pi_I^\top (I_{II} - P_{II}) = \pi_S^\top P_{SI} \implies \pi_I^\top = \pi_S^\top P_{SI} N$. Substituting $\pi_I^\top = \pi_S^\top P_{SI} N$ into $\pi^\top g = \pi_S^\top g_S + \pi_I^\top g_I$ yields $\pi^\top g = \pi_S^\top (g_S + P_{SI} N g_I) = \pi_S^\top \widehat{g}_S$, and $\pi_S^\top T_S = \pi_S^\top P_{SS} + \pi_I^\top P_{IS} = \pi_S^\top$ gives $\pi_S^\top (I_{SS} - T_S) h_S = 0$.
2. For $i = j$, $(I - L)_{ii} = 1 - x_i = q s_i = q s_i (I - P)_{ii}$; for $i \ne j$, $(I - L)_{ij} = -q A_{ij} x_j = -q s_i P_{ij} = q s_i (I - P)_{ij}$. Thus $I - L = q \operatorname{diag}(s)(I - P)$. Restricting to $I \times I$ and inverting gives $N_L = q^{-1} N_P \operatorname{diag}(s_I)^{-1}$; then $L_{SI} N_L L_{IS} = (q \operatorname{diag}(s_S) P_{SI})(q^{-1} N_P \operatorname{diag}(s_I)^{-1})(q \operatorname{diag}(s_I) P_{IS}) = q \operatorname{diag}(s_S) P_{SI} N_P P_{IS}$, proving $I_{SS} - T^{(L)}_S = q \operatorname{diag}(s_S)(I_{SS} - T^{(P)}_S)$, and $\widehat{g}^{(L)}_S = \operatorname{diag}(s_S) g^{(P)}_S + (q \operatorname{diag}(s_S) P_{SI})(q^{-1} N_P \operatorname{diag}(s_I)^{-1})(\operatorname{diag}(s_I) g^{(P)}_I) = \operatorname{diag}(s_S) \widehat{g}^{(P)}_S$.
3. Apply `SchurMonotonicity.crabtree_haynsworth_quotient` to the $(|V| + 1) \times (|V| + 1)$ bordered matrix $\widetilde{M} = \begin{pmatrix} I - P & -g \\ 0 & 1 \end{pmatrix}$: the Schur complement of $(I - P)_{II}$ in $\widetilde{M}$ is $\begin{pmatrix} I_{SS} - T_S & -\widehat{g}_S \\ 0 & 1 \end{pmatrix}$, so eliminating $I$ and then $S \setminus K$ equals eliminating $I \cup (S \setminus K) = K^c$ in one step.
4. When $P_{AB} = 0$ and $P_{BA} = 0$, $I_{II} - P_{II} = (I_{AA} - P_{AA}) \oplus (I_{BB} - P_{BB})$, so $N = (I_{AA} - P_{AA})^{-1} \oplus (I_{BB} - P_{BB})^{-1}$ and $P_{SI} N g_I = P_{SA} N_A g_A + P_{SB} N_B g_B$.
5. By `StationaryQuadratic.one_sub_schurTraceChain_eq_schurComp` and `SchurMonotonicity.crabtree_haynsworth_quotient`, eliminating $S'$ from $I_{SS} - T_S$ reduces $I - P$ to $\{s_0\}$ in one step via $I_{V \setminus \{s_0\}} - P_{V \setminus \{s_0\}}$, so $I_{S'S'} - (T_S)_{S'S'}$ is invertible with $N_{S'} \ge 0$ by `isInvNonneg_one_sub_principalSub_compl`. From $h_S(s_0) = 0$ and $(I_{S'S'} - (T_S)_{S'S'}) h_{S'} = c \mathbf{1}_{S'} - (\widehat{g}_S)_{S'}$:
   - On $S'$: $(\widehat{g}_S)_{S'} + (I_{S'S'} - (T_S)_{S'S'}) h_{S'} - (T_S)_{S', s_0} \cdot 0 = c \mathbf{1}_{S'}$.
   - At $s_0$: $(\widehat{g}_S)_{s_0} - (T_S)_{s_0, S'} N_{S'}(c \mathbf{1}_{S'} - (\widehat{g}_S)_{S'}) = \bigl[(\widehat{g}_S)_{s_0} + (T_S)_{s_0, S'} N_{S'}(\widehat{g}_S)_{S'}\bigr] - c \tau_{s_0} = (1 + \tau_{s_0}) c - \tau_{s_0} c = c$.
   Taking $\pi_S^\top (\cdot)$ of $\widehat{g}_S + (I_{SS} - T_S) h_S = c \mathbf{1}_S$ gives $\pi^\top g = \pi_S^\top \widehat{g}_S = c\,\pi(S) \implies c = \frac{\pi^\top g}{\pi(S)}$, and applying the same formula directly to the reward $e_{s_0}$ on $T_S$ gives $\pi_{s_0} = \frac{\pi(S)}{1 + \tau_{s_0}}$, i.e. $1 + \tau_{s_0} = \frac{\pi(S)}{\pi_{s_0}}$. $\blacksquare$

---

### 2.2 Unconditional `WeightedCH D 3` and Strict $C < 1$ on All Unidirectional 3-Block Biregular `QFree(3)` Digraphs

#### Theorem B.2 (Unconditional Closure of Unidirectional 3-Block Biregular `QFree(3)` Digraphs)
Let $D = (V, A)$ be a finite `QFree(3)` digraph admitting a partition $V = V_0 \sqcup V_1 \sqcup V_2$ ($n_k := |V_k| \ge 1$) that is **block-out-regular** (`∀ u ∈ V_i, |O_D(u) ∩ V_j| = d_{ij}`) and **unidirectional across blocks**:
$$d_{10} = d_{21} = d_{02} = 0 \qquad (\text{cross-arcs flow strictly } V_0 \to V_1 \to V_2 \to V_0).$$
Put $a_i := 1 - \frac{1 + 3 d_{ii}}{n_i}$ and $p_{01} := \frac{d_{01}}{n_1},\ p_{12} := \frac{d_{12}}{n_2},\ p_{20} := \frac{d_{20}}{n_0} \in [0, 1]$.

1. **(3-Cycle Pigeonhole Law):** If $D$ is **cross-biregular** (every $w \in V_j$ also has constant in-degree $d'_{ij} = p_{ij} n_i$ from $V_i$) and $p_{01}, p_{12}, p_{20} > 0$, then:
   $$p_{01} + p_{12} \le 1, \qquad p_{12} + p_{20} \le 1, \qquad p_{20} + p_{01} \le 1.$$
2. **(Strict Stationary Quadratic Bound $C < 1$ & Full $[0, 2]$ Power-Tilt Closure):** Assume $D$ is cross-biregular with $a_0, a_1, a_2 \ge 0$, $p_{01}, p_{12}, p_{20} > 0$, and $(I + 3A)x = \mathbf{1}$ has $x > 0$. Then:
   $$C = m^\top (I + 3A) m < 1 \quad \text{strictly}, \qquad \sigma = \sum_{v \in V} x_v \ge \frac{1}{C} > 1,$$
   and every power-tilted stationary score satisfies $U_\beta > 0$ for all $\beta \in [0, 2]$ (in particular $\mathcal{S}_D(x) / \Lambda = U_1 \ge 1 - C > 0$).
3. **(Unconditional `WeightedCH D 3`):** If $D$ is cross-biregular on $V_0 \sqcup V_1 \sqcup V_2$ with $d_{10} = d_{21} = d_{02} = 0$ and each induced block $D[V_i]$ satisfies $n_i \ge 3 d_{ii} + 1$ ($a_i \ge 0$), then $D$ satisfies **`WeightedCH D 3`** unconditionally (without assuming $x > 0$ or strong connectivity).

**Proof.**
1. Fix any $v_0 \in V_0$. Since $p_{01} > 0$, pick $u_1 \in O_D(v_0) \cap V_1$. Because $D$ is `QFree(3)`, $O_D(u_1) \cap V_2$ (of size $d_{12} = p_{12} n_2$) must be disjoint from $I_D(v_0) \cap V_2$ (of size $d'_{20} = p_{20} n_2$, using cross-biregularity) inside $V_2$ (of size $n_2$); hence $(p_{12} + p_{20}) n_2 \le n_2 \implies p_{12} + p_{20} \le 1$. Cyclic permutation of $(0, 1, 2)$ yields $p_{20} + p_{01} \le 1$ and $p_{01} + p_{12} \le 1$. *(Remark: proving $p_{12} + p_{20} \le 1$ used only $p_{01} > 0$ and cross-biregularity, without requiring $p_{10} = 0$ — the exact fact used in Obstruction B.2 below.)*
2. By block-out-regularity and uniqueness of $x = (I + 3A)^{-1} \mathbf{1}$, $x$ is constant on each block $V_i$; write $X_i := n_i x|_{V_i} > 0$ for the block load masses, and similarly by cross-biregularity $m$ has block probabilities $m_0, m_1, m_2 > 0$ ($m_0 + m_1 + m_2 = 1$). The $3 \times 3$ quotient load equations $(I + 3 A_*) X = \mathbf{1}$ read:
   $$(1 - a_0) X_0 + 3 p_{01} X_1 = 1, \qquad (1 - a_1) X_1 + 3 p_{12} X_2 = 1, \qquad (1 - a_2) X_2 + 3 p_{20} X_0 = 1.$$
   Put $A := p_{01} X_1 > 0$, $B := p_{12} X_2 > 0$, $E := p_{20} X_0 > 0$. Because $(1 - a_i) X_i > 0$, each of $A, B, E$ is strictly less than $\frac{1}{3}$. Stationarity $L_*^\top m = m$ for $L_* = \begin{pmatrix} (1-a_0)X_0 & 3A & 0 \\ 0 & (1-a_1)X_1 & 3B \\ 3E & 0 & (1-a_2)X_2 \end{pmatrix}$ reads $m_0 (1 - (1 - a_0) X_0) = 3 E m_2$, i.e. $3 A m_0 = 3 E m_2$, and similarly $3 B m_1 = 3 A m_0$:
   $$m_0 A \;=\; m_1 B \;=\; m_2 E \;=:\; \Phi > 0 \qquad (\text{steady-state cyclic flux balance}).$$
   Expanding $1 - C = (m_0 + m_1 + m_2)^2 - m^\top M_* m$ gives
   $$1 - C \;=\; \sum_{i=0}^2 a_i m_i^2 + (2 - 3 p_{01}) m_0 m_1 + (2 - 3 p_{12}) m_1 m_2 + (2 - 3 p_{20}) m_2 m_0.$$
   Since $a_i \ge 0$ and $m_i = \Phi / (A, B, E)_i$, dividing the cross-sum by $\frac{\Phi^2}{A B E} > 0$ leaves $\Delta_{\mathrm{cross}} := (2 - 3 p_{01}) E + (2 - 3 p_{12}) A + (2 - 3 p_{20}) B$:
   - **Case 1 ($\max\{p_{01}, p_{12}, p_{20}\} \le \frac{2}{3}$):** Every coefficient $2 - 3 p \ge 0$, and at least two are $> 0$ because $p_{01} + p_{12} \le 1 < \frac{4}{3}$; since $A, B, E > 0$, $\Delta_{\mathrm{cross}} > 0 \implies C < 1$.
   - **Case 2 (One density exceeds $\frac{2}{3}$; by cyclic symmetry, $p_{01} = \frac{2}{3} + \delta$ with $0 < \delta \le \frac{1}{3}$):** By Part 1, $p_{12}, p_{20} \le \frac{1}{3} - \delta$, so $2 - 3 p_{12} \ge 1 + 3\delta$ and $2 - 3 p_{20} \ge 1 + 3\delta$, while $2 - 3 p_{01} = -3\delta$. Hence $\Delta_{\mathrm{cross}} \ge (A + B) + 3\delta(A + B - E)$. From $(1 - a_1) X_1 + 3 B = 1$ and $0 \le a_1 < 1$, we have $3 B \ge 1 - X_1 = 1 - \frac{A}{p_{01}}$, so
     $$A + B \;\ge\; \frac{1}{3} + A\left(1 - \frac{1}{3 p_{01}}\right) \;>\; \frac{1}{3} \;>\; E \qquad \left(\text{as } 3 p_{01} > 2 > 1\right),$$
     giving $\Delta_{\mathrm{cross}} > \frac{1}{3} > 0$ and $C < 1$.
   Cauchy–Schwarz gives $1 \le C \sigma \implies \sigma \ge \frac{1}{C} > 1$, and Study #120 §2.3 gives $U_\beta > 0$ for all $\beta \in [0, 2]$.
3. For arbitrary vertex weights $w : V \to \mathbb{R}_{\ge 0}$ with $w(V) = 1$, replace $w$ by its block average $\overline{w}(u) := \frac{W_i}{n_i}$ ($u \in V_i$, $W_i := w(V_i)$). By cross-biregularity and internal regularity of $D[V_i]$, $\min_{u \in V} \mathrm{wOutDeg}\ D\ w\ u \le \min_{i : W_i > 0} \mathrm{wOutDeg}\ D\ \overline{w}\ u_i$, and $3 \overline{w}(O_D(u_i)) + \overline{w}(u_i) = \frac{1 + 3 d_{ii}}{n_i} W_i + 3 p_{i, i+1} W_{i+1} = (M_* W)_i$. Thus `WeightedCH D 3` holds unless there exists $W \ge 0$ ($\sum_i W_i = 1$) with $(M_* W)_i > 1$ for every $i \in U := \mathrm{supp}(W)$. For $|U| = 1$ ($U = \{i\}$), $(M_* W)_i = 1 - a_i \le 1$; for $|U| = 2$ ($U = \{0, 1\}$, say), $(M_* W)_1 = (1 - a_1) W_1 < 1$. Hence any counterexample requires $U = \{0, 1, 2\}$ with $(M_* - J) W > 0$ while no proper nonempty subset of $\{0, 1, 2\}$ admits a positive witness, i.e. `IsMinimalPosSupport (M_* - J) Finset.univ`. By `SignedSupport.minimal_support_sub_allOnes_primal_dual_eq` and `StationaryQuadratic.minimal_support_load_stationaryQuad_sub_one_ge_inv_mass`, this forces $M_* X = \mathbf{1}$ to have $X > 0$, $\sigma = \sum X_i < 1$, and $C \ge \frac{1}{\sigma} > 1$, contradicting Part 2 ($C < 1$). $\blacksquare$

---

### 2.3 12-Line Analytic Closure of Astra #120's 4-Parameter Private-Periphery 3-Block Family $D(v, r, m, h)$

Recall from Study #120 §4 the 4-parameter 3-block biregular `QFree(3)` family $D(v, r, m, h)$ ($r, m, h \ge 1$, $v \ge 3r + 1$, $l := v - 1 - r \ge 2r$):
- **Core $X \cong \mathbb{Z}_v$** ($|X| = v$): internal circulant steps $\{1, \dots, r\}$; each $i \in X$ sends arcs to its private fiber $Y_i$ ($|Y_i| = m$, $|Y| = v m$).
- **Middle layer $Y = \bigsqcup_{i \in X} Y_i$** ($Y$ independent): each $y \in Y_i$ sends arcs back to $X \setminus \{i, i - 1, \dots, i - r\}$ ($l = v - 1 - r$ arcs, avoiding all $\le 3$-cycles!) and to its private fiber $Z_y$ ($|Z_y| = h$, $|Z| = v m h$).
- **Outer layer $Z = \bigsqcup_{y \in Y} Z_y$** ($Z$ independent): each $z \in Z_y$ ($y \in Y_i$) sends arcs back to $X \setminus \{i\}$ ($v - 1$ arcs, avoiding 3-cycles $i \to y \to z \to i$!).

Note that $D(v, r, m, h)$ is **not** unidirectional across blocks ($X \leftrightarrow Y$ is bidirectional!), breaks the 2-block half-ratio ceiling ($\rho \to \frac{9}{17} > \frac{1}{2}$; e.g. $\rho = \frac{4501}{8101} > \frac{1}{2}$ at $(34, 11, 22, 11)$), and violates dual positivity ($(I + 3 A^\top) y = \mathbf{1}$ has $y_Z < 0$, e.g. $y_Z = -\frac{7}{26}$ on the 20-vertex graph $D(4, 1, 2, 1)$).

#### Theorem B.3 (Analytic $C < 1$, $\widehat{g}_X > 0$, and $[0, 2]$ Tilt Closure for All Positive-Load $D(v, r, m, h)$)
Let $r, m, h \ge 1$ and $v \ge 3r + 1$ be integers.
1. **(Exact Positive-Load Domain & Periphery Schur Elimination):** The per-vertex load system $(I + 3A) x = \mathbf{1}$ has solution
   $$x_0 = \frac{1 + 3 m (3 h - 1)}{(1 + 3 r) + 3 m \bigl(9 h (v - 1) - 3(v - 1 - r)\bigr)}, \qquad x_2 = 1 - 3(v - 1) x_0, \qquad x_1 = \frac{1 - (1 + 3 r) x_0}{3 m},$$
   which satisfies $x > 0$ if and only if $3(v - 1)(1 + 3 m(3 h - 1)) < (1 + 3 r) + 3 m(9 h(v - 1) - 3(v - 1 - r))$ (in particular, $x_2 > 0$ forces $v \le r(3 m + 1) + 1$; at the extremal base $v = 3 r + 1$, $x > 0$ holds for **all** $r, m, h \ge 1$). Because the periphery $I := Y \sqcup Z$ is a directed forest of length-1 edges $Y \to Z$, its Chain-1 fundamental matrix is strictly unitriangular:
   $$N_{II} = (I_{II} - P_{II})^{-1} = \begin{pmatrix} I_{YY} & P_{YZ} \\ 0 & I_{ZZ} \end{pmatrix}.$$
2. **(12-Line Proof of $C < 1$):** Whenever $x > 0$, the stationary quadratic of $D(v, r, m, h)$ satisfies **$C < 1$ strictly** (maximizing on our 5,428-instance verification sweep at $C = \frac{923315965}{1003133388} < 1$). Consequently $\sigma \ge \frac{1}{C} > 1$, the Schur-eliminated core reward $\widehat{g}_X$ is a strictly positive constant vector on $X$, and $U_\beta > 0$ for all $\beta \in [0, 2]$.

**Proof of Part 2 (12 Lines).**
1. From $x_2 = 1 - 3(v - 1) x_0 > 0$ and $v - 1 \ge 3 r$, we have $x_0 < \frac{1}{3(v - 1)} \le \frac{1}{9 r}$.
2. Substituting this into $3 m x_1 = 1 - (1 + 3 r) x_0$ gives $3 m x_1 > 1 - \frac{1 + 3 r}{9 r} = \frac{6 r - 1}{9 r} \ge \frac{5}{9}$ (as $r \ge 1$).
3. Stationarity of Chain 2 on blocks $(X, Y, Z)$ gives unnormalized dual block masses $(1, w_1, w_2)$ ($m_i = w_i / W$, $W = 1 + w_1 + w_2$) with
   $$w_1 = \frac{3 m x_1}{1 - x_1} > 3 m x_1 > \frac{5}{9}, \qquad w_2 = w_1 \frac{3 h x_2}{1 - x_2} > 0.$$
4. The $3 \times 3$ quotient parameters of $D(v, r, m, h)$ are $a_0 = \frac{v - 3 r - 1}{v}$, $a_1 = 1 - \frac{1}{v m}$, $a_2 = 1 - \frac{1}{v m h} \ge 0$, and $p_{01} = \frac{1}{v}$, $p_{10} = \frac{v - 1 - r}{v}$, $p_{12} = \frac{1}{v m}$, $p_{20} = \frac{v - 1}{v}$, $p_{02} = p_{21} = 0$.
5. Expanding $(1 - C) W^2 = \sum_{i=0}^2 a_i w_i^2 + \bigl(2 - 3(p_{01} + p_{10})\bigr) w_1 + (2 - 3 p_{12}) w_1 w_2 + (2 - 3 p_{20}) w_2$, split into $\mathrm{Group}_1 + \mathrm{Group}_2$:
6. **$\mathrm{Group}_1$ ($w_2$-terms):** $\mathrm{Group}_1 := w_2\bigl[a_2 w_2 + (2 - \frac{3}{v m}) w_1 + (2 - \frac{3(v - 1)}{v})\bigr]$. Since $m \ge 1 \implies 2 - \frac{3}{v m} \ge 2 - \frac{3}{v} > 0$ (as $v \ge 4$) and $w_1 > \frac{5}{9}$, while $2 - \frac{3(v - 1)}{v} = \frac{3}{v} - 1$:
   $$\mathrm{Group}_1 \;\ge\; w_2\left[a_2 w_2 + \left(2 - \frac{3}{v}\right)\frac{5}{9} + \frac{3}{v} - 1\right] \;=\; w_2\left(a_2 w_2 + \frac{1}{9} + \frac{4}{3 v}\right) \;>\; 0.$$
7. **$\mathrm{Group}_2$ ($w_2$-free terms):** Put $d_v := v - 3 r - 1 \ge 0$. Note $a_0 = \frac{d_v}{v}$, $a_1 = 1 - \frac{1}{v m} \ge 1 - \frac{1}{v} = \frac{v - 1}{v}$, and $2 - 3(p_{01} + p_{10}) = 2 - \frac{3(v - r)}{v} = \frac{3 r - v}{v} = -\frac{d_v + 1}{v}$. Hence
   $$v \cdot \mathrm{Group}_2 \;\ge\; d_v + (v - 1) w_1^2 - (d_v + 1) w_1.$$
8. If $\frac{5}{9} < w_1 \le 1$: $d_v + (v - 1) w_1^2 - (d_v + 1) w_1 = d_v(1 - w_1) + w_1\bigl((v - 1) w_1 - 1\bigr) > 0$, because $d_v(1 - w_1) \ge 0$ and $(v - 1) w_1 - 1 > 3 \cdot \frac{5}{9} - 1 = \frac{2}{3} > 0$!
9. If $w_1 > 1$: using $v - 1 = d_v + 3 r \ge d_v + 3$, we get $d_v + (v - 1) w_1^2 - (d_v + 1) w_1 \ge d_v(w_1^2 - w_1 + 1) + w_1(3 w_1 - 1) > 0$!
10. Therefore $(1 - C) W^2 = \mathrm{Group}_1 + \mathrm{Group}_2 > 0 \implies C < 1$ strictly!
11. By Theorem B.1 Part 1–2, $\pi_X^\top \widehat{g}^{(P)}_X = \pi^\top g^{(P)} = \frac{\mathcal{S}_D(x) / \Lambda}{\sum_k m_k s_k} \ge \frac{1 - C}{\sum_k m_k s_k} > 0$, and by $\mathbb{Z}_v$-automorphism symmetry of $D(v, r, m, h)$, $\widehat{g}^{(P)}_X$ is constant on $X$, hence **strictly positive at every vertex of $X$**! $\blacksquare$

---

### 2.4 Sharp Positive-Support Obstructions B.1 & B.2

To prevent dead-end proof attempts on full `CH(3)`, we document two exact positive-support obstructions verified in `Suite 5`.

#### Obstruction B.1 (Unshifted Pointwise $\widehat{g}_S \ge 0$ Fails Even Under Simultaneous $x > 0, y > 0$ on Independent Pairs of SBAs)
Study #124 §2.1 showed that naive stationary rewards can fail when $(I + 3A)x = \mathbf{1}$ has a negative coordinate, and asked whether conditioning on $x > 0$ makes the Schur-eliminated reward $\widehat{g}_S = g_S + P_{SI} N g_I$ pointwise nonnegative on a structured retained set $S$ (such as an independent set or core).
- For $n \le 5$ (`Suite 5`: all $6$ labeled positive-load strong `QFree(3)` digraphs at $n = 4$ and all $84$ at $n = 5$; likewise across all $1,514$ canonical classes at $n = 6$ and all independent pairs across all $651$ canonical classes at $n = 7$), unshifted $\widehat{g}_S \ge 0$ fails on adjacent 2-subsets ($60$ labeled pairs at $n = 5$), while **passing on every independent pair for $n \le 7$**.
- **At $n = 9$ (4-Vertex Independent Set Failure):** On Study #120's self-converse 9-vertex digraph $C_4[H, 1, 1, 1]$ (where **both** $x > 0$ and reverse load $y = x_{\mathrm{rev}} > 0$!), unshifted $\widehat{g}^{(P)}_S$ fails on the 3-vertex cycle base $S = \{6, 7, 8\}$ **and** on the **4-vertex independent set** $S = \{0, 1, 4, 7\}$:
  $$\bigl(\widehat{g}^{(P)}_{\{0, 1, 4, 7\}}\bigr)_4 \;=\; -\frac{418893}{338792668} \;<\; 0.$$
- **At $n = 11$ (2-Vertex Independent Pair Failure on a Saturated Bilateral Antichain):** On Neon #46's 11-vertex saturated bilateral antichain $C_4[G_8, 1, 1, 1]$ (`is_saturated_bilateral_antichain == True`, $x > 0$, **and** $y > 0$!), unshifted $\widehat{g}^{(P)}_S$ fails even on the **2-vertex independent pair** $S = \{2, 9\}$:
  $$\bigl(\widehat{g}^{(P)}_{\{2, 9\}}\bigr)_2 \;=\; -\frac{315364229708595195818521623387748797828561731}{39126281450467381989400004060586187182636199066} \;<\; 0.$$
- **Resolution:** On both witnesses, $\mathcal{S}_D(x) > 0$ and $C < 1$ hold, and Theorem B.1 Part 5's constructive pinned M-matrix Kac–Poisson potential $h_S$ immediately levels $\widehat{g}^{(P)}_S + (I_{SS} - T_S) h_S = c \mathbf{1}_S > 0$ (e.g. $c = +\frac{67008561202280398547379}{1762286381025584224669580} > 0$ on $C_4[H, 1, 1, 1]$). **Takeaway:** Any Schur-reduced `CH(3)` proof must incorporate the coboundary $(I_{SS} - T_S) h_S$ (or bound $C = m^\top M m$ / $U_2$), never unshifted entrywise $\widehat{g}_S \ge 0$.

---

#### Obstruction B.2 (Pigeonhole Refutation of Astra #120's $M_*$, Exact Directed-Bridge Quotient with $C = \frac{555116}{555025} > 1$, & Kneser Barrier)
1. **(Refutation of Astra #120 §3.3's 256-Denominator Quotient):** Astra #120 §3.3 exhibited the $3 \times 3$ matrix $M_{\mathrm{A120}} = \frac{1}{256}\begin{pmatrix} 256 & 651 & 0 \\ 105 & 256 & 404 \\ 371 & 0 & 256 \end{pmatrix}$ as an abstract weighted-SNC candidate violating $C \le 1$. Notice $M_{\mathrm{A120}}$ has $p_{02} = p_{21} = 0$ and $p_{01} = \frac{651}{768} > 0$, yet
   $$p_{12} + p_{20} \;=\; \frac{404}{768} + \frac{371}{768} \;=\; \frac{775}{768} \;>\; 1,$$
   violating the 3-cycle pigeonhole inequality $p_{12} + p_{20} \le 1$ (Theorem B.2 Part 1, which did not use $p_{10} = 0$!). Thus $M_{\mathrm{A120}}$ is **never** realizable by any 3-block biregular `QFree(3)` digraph.
2. **(Exact Directed-Bridge Quotient Surviving All Pigeonhole, In-Degree, & 3D Weighted-SNC Constraints with $C > 1$):** Enforcing **all** known local `QFree(3)` constraints on the 3-block directed-bridge class ($p_{02} = p_{21} = 0$, $p_{01} + p_{10} \le 1$, $p_{01} + p_{12} \le 1$, $p_{01} + p_{20} \le 1$, $p_{12} + p_{20} \le 1$, internal in-degree bounds $p_{10} \le \frac{2 + a_0}{3}$ and $p_{01} \le \frac{2 + a_1}{3}$ from $O(v_0) \cap V_0$ missing $I(u_1) \cap V_0$ when $p_{01} > 0$, and full 3D weighted-SNC on all principal subsets of $\{0, 1, 2\}$), consider the exact tuple:
   $$(a_0, a_1, a_2;\ p_{01}, p_{10}, p_{12}, p_{20}) \;=\; \left(0,\ 0,\ \frac{3}{4};\ \frac{1}{2},\ \frac{1}{4},\ \frac{1}{2},\ \frac{1}{2}\right), \qquad M_* = \begin{pmatrix} 1 & 3/2 & 0 \\ 3/4 & 1 & 3/2 \\ 3/2 & 0 & 1/4 \end{pmatrix}.$$
   Exact rational evaluation (`Suite 5`) yields:
   $$X = \left(\frac{71}{107},\ \frac{24}{107},\ \frac{19}{107}\right) > 0, \qquad \sigma = \frac{114}{107} > 1, \qquad \frac{\mathcal{S}}{\Lambda} = \frac{6853}{159430} > 0, \qquad C = \frac{555116}{555025} = 1 + \frac{91}{555025} > 1!$$
   Notice two critical facts:
   - First, even on this extreme algebraic tuple where $C > 1$, the stationary score $\mathcal{S}/\Lambda = \frac{6853}{159430} > 0$ **remains strictly positive** (rescued by the non-edge quadratic variance $E_{R, 2} > C - 1 = \frac{91}{555025}$)!
   - Second, why has **no** actual finite `QFree(3)` digraph ever reached $C > 1$ (including all positive-load strong `QFree(3)` digraphs on $n \le 7$, $C_5$-blowups, and 3-orbit circulants up to $n = 48$, which peak on $\mathbb{Z}_{10}$ at $C = \frac{711099326}{712937405} \approx 0.997422 < 1$)? On any 3-orbit Cayley/Abelian realization over an Abelian group $\Gamma$ ($|\Gamma| = m$), realizing $p_{01} = p_{12} = p_{20} = \frac{1}{2}$ with $0 \notin S_{01} + S_{12} + S_{20}$ requires $|S_{01} + S_{12}| \le \frac{m}{2} = |S_{01}| + |S_{12}| - \frac{m}{2}$; by **Kneser's Sumset Theorem**, $S_{01}, S_{12}, S_{20}$ must each be a single coset of an index-2 subgroup $H \le \Gamma$! Then $S_{01}$ and $-S_{10}$ ($|S_{10}| = m/4$) forces $S_{00} + S_{10} \subseteq \Gamma \setminus (-S_{01}) = H$-coset, confining the internal step set $S_{00}$ of $V_0$ to a **single coset of $H$** — where a `QFree(3)` subset of $H$ or $\Gamma \setminus H$ can have size at most $\lfloor m/4 \rfloor$, forcing $a_0 = 1 - \frac{1 + 3|S_{00}|}{m} \ge \frac{1}{4} > 0$ and blocking $(a_0, a_1) = (0, 0)$!

---

## Part III — Concrete Lean 4.35 Formalization Blueprint for `DATG`

Every theorem proved in Parts I and II maps cleanly onto existing `DATG` modules without `sorry`, without `native_decide`, and strictly within `[propext, Classical.choice, Quot.sound]`.

### 3.1 Existing `DATG` Anchor Declarations

- **`DATG.Core.BackwardSeparator`:**
  - `restrictOut`, `seedBall`, `backBall`, `backLayer`, `exists_source_of_card_le_q`
  - `transferGraph`, `transferWeight`, `wOutDeg_transfer_cases`, `wOutDeg_le_transfer`, `wSet_transfer_erase_eq`, `seedBall_transfer_subset`, `qFree_transfer_of_single_entry`
- **`DATG.Core.LightCycleCharge`:**
  - `IsDirCycleSet`, `isDirCycleSet_of_no_source_card_le_succ`, `IsOutModule`, `IsOutPrime`, `lightCharge_transfer_le`, `realWeighted_local_seedBall_subdiagonal_allQ`
- **`DATG.Core.StationaryQuadratic`:**
  - `loadMatrix`, `outMass`, `inMass`, `nonNbhd`, `nonMass`, `weightBiasedMarkov`, `secondMarkov`, `dualMeasure`, `dualLambda`, `dualProb`, `incomingGap`, `stationaryScore`, `stationaryQuad`
  - `schurTraceChain`, `one_sub_schurTraceChain_eq_schurComp`, `isInvNonneg_one_sub_principalSub_compl`, `schurTraceChain_stochastic_and_stationary`, `schurTraceChain_separator_decomp`, `minimal_support_load_stationaryQuad_sub_one_ge_inv_mass`
- **`DATG.Core.SignedSupport` & `DATG.Core.SchurMonotonicity`:**
  - `IsMinimalPosSupport`, `minimal_pos_support_inv_nonneg`, `minimal_support_sub_allOnes_primal_dual_eq`, `crabtree_haynsworth_quotient`, `bordered_schur_inv`
- **`DATG.Targets.CH.UpperHalfPlane` & `DATG.Targets.CH.ConnectivityAndStationary`:**
  - `WeightedCH`, half-radius ball disjointness & Cauchy–Schwarz summation (`realWeighted_subdiagonal_order_allQ`).

---

### 3.2 Track A Lean 4.35 Blueprint (`DATG.Core.BackwardSeparator` + New `DATG.Core.PackingTrapCharge`)

1. **Exact Many-Gate Transfer Equivalence (add to `DATG.Core.BackwardSeparator`):**
   ```lean
   theorem qFree_transferGraph_iff [DecidableEq V]
       (G : Digraph V) (q : ℕ) (hq : 1 ≤ q) (hfree : QFree G q)
       (u z : V) (huz : u ≠ z) (hno : ¬ G.adj z u) :
       QFree (transferGraph G u z) q ↔
         ∀ r : ℕ, 1 ≤ r → r ≤ q → ¬ ReachIn G r z u
   ```
   *Proof strategy:* Induction on walk length $m \le q$ choosing a minimum-length nonempty closed walk in `transferGraph G u z`; if $z$ occurred behind two new arcs, split the walk at the two occurrences of $z$ (`ReachIn` concatenation/splitting already used in `qFree_transfer_of_single_entry`).

2. **Prefix Acyclicity at $|B_\gamma| \le q + 1$ (new `DATG.Core.PackingTrapCharge`):**
   ```lean
   theorem backBall_card_le_q_of_lt_succ_succ [Fintype V] [DecidableEq V]
       (G : Digraph V) (X : Finset V) (q γ h : ℕ) (c : V)
       (hq : 2 ≤ q) (hγ : γ ≤ q - 1) (hh1 : 1 ≤ h) (hhγ : h ≤ γ)
       (hfree : QFree G q) (hc : c ∈ X)
       (hnsrc : ∀ v ∈ X, ∃ p ∈ X, G.adj p v)
       (hcard : (backBall (restrictOut G X) c γ).card ≤ q + 1) :
       (backBall (restrictOut G X) c (h - 1)).card ≤ q
   ```
   *Proof strategy:* By contradiction: `Finset.eq_of_subset_of_card_le` forces `backBall ... (h - 1) = backBall ... h` of card `q + 1`; apply `LightCycleCharge.isDirCycleSet_of_no_source_card_le_succ` to show unique parent in `X` for every vertex of `B_{h-1}`, then bound `(backBall ... (h - 1)).card ≤ h ≤ γ ≤ q - 1` by induction on `t := h - 1`.

3. **Higher-Excess Trap & Disjoint-Packing Charge (`DATG.Core.PackingTrapCharge`):**
   ```lean
   def trapDeficit [Fintype V] [DecidableEq V]
       (G : Digraph V) (w : V → ℝ) (δ : ℝ) (T : Finset V) : ℝ :=
     2 * δ - wSet w (T ∪ T.biUnion (outNbrs G))

   def IsLightTrap2 [Fintype V] [DecidableEq V]
       (G : Digraph V) (w : V → ℝ) (q : ℕ) (δ : ℝ) (T : Finset V) : Prop :=
     q + 1 ≤ T.card ∧ T.card ≤ q + 2 ∧
     (∀ x ∈ T, (∃ p ∈ T, G.adj p x) ∧ (∃ y ∈ T, G.adj x y)) ∧
     (∀ x ∈ T, δ ≤ wOutDeg G w x) ∧
     0 < trapDeficit G w δ T

   noncomputable def packingTrapCharge [Fintype V] [DecidableEq V]
       (G : Digraph V) (w : V → ℝ) (q : ℕ) (δ : ℝ) (S : Finset V) : ℝ :=
     ((S.powerset.filter (fun T => by classical exact IsLightTrap2 G w q δ T)).powerset.filter
       (fun P => (P : Set (Finset V)).PairwiseDisjoint id)).sup'
       ⟨∅, by simp⟩ (fun P => P.sum (trapDeficit G w δ))
   ```
   Follow immediately with:
   - `wSet_union_outNbrs_le_transfer` (Lemma A.2c — 15 lines of `Finset` case analysis on `z ∈ U` / `u ∈ U`);
   - `packingTrapCharge_transfer_le` (Lemma A.2d — `Finset.sup'_le` via Case-B exclusion at `δ ≤ q + 2`);
   - `realWeighted_local_seedBall_second_subdiagonal_allQ` (Theorem A.2e) and `realWeighted_trapFree_second_subdiagonal_order_evenQ` (Theorem A.3).

---

### 3.3 Track B Lean 4.35 Blueprint (`DATG.Core.StationaryQuadratic` + `DATG.Targets.CH.UnidirectionalThreeBlock`)

1. **Inhomogeneous Schur Reward & Constructive Kac–Poisson Potential (append to `DATG.Core.StationaryQuadratic`):**
   ```lean
   noncomputable def schurReward [Fintype V] [DecidableEq V]
       (P : Matrix V V ℝ) (g : V → ℝ) (S : Finset V) :
       {i // i ∈ S} → ℝ :=
     blockVec g S +
       (blockSub P S Sᶜ * (1 - principalSub P Sᶜ)⁻¹).mulVec (blockVec g Sᶜ)

   theorem schurReward_stationary_conservation [Fintype V] [DecidableEq V]
       (P : Matrix V V ℝ) (π g : V → ℝ) (S : Finset V)
       (hStat : Pᵀ.mulVec π = π)
       (hInv : IsUnit (1 - principalSub P Sᶜ)) :
       dotProduct π g = dotProduct (blockVec π S) (schurReward P g S)

   theorem secondMarkov_schurReward_eq_outMass_smul [Fintype V] [DecidableEq V]
       (A : Matrix V V ℝ) (q : ℝ) (hq : 0 < q) (x g : V → ℝ)
       (hLoad : (loadMatrix A q).mulVec x = allOnes V)
       (hs : ∀ i, 0 < outMass A x i) (S : Finset V)
       (hInvP : IsUnit (1 - principalSub (weightBiasedMarkov A x) Sᶜ)) :
       schurReward (secondMarkov A q x) (fun i => outMass A x i * g i) S =
         fun i => outMass A x i.1 * schurReward (weightBiasedMarkov A x) g S i

   theorem exists_kacPoisson_coboundary_eq_const [Fintype V] [DecidableEq V]
       (P : Matrix V V ℝ) (π g : V → ℝ) (S : Finset V) (s₀ : {i // i ∈ S})
       (hP_nonneg : ∀ i j, 0 ≤ P i j) (hP_row : P.mulVec (allOnes V) = allOnes V)
       (hπ_pos : ∀ i, 0 < π i) (hStat : Pᵀ.mulVec π = π) :
       ∃ hS : {i // i ∈ S} → ℝ,
         hS s₀ = 0 ∧
         schurReward P g S + (1 - schurTraceChain P S).mulVec hS =
           fun _ => dotProduct π g / (S.sum π)
   ```
   *Proof strategy:* Notice `isInvNonneg_one_sub_principalSub_compl` ALREADY exists in `StationaryQuadratic.lean` and applies directly to `T_S := schurTraceChain P S` on subtype `{i // i ∈ S}` with `S' := Finset.univ.erase s₀` because `schurTraceChain_stochastic_and_stationary` ALREADY proves `T_S` is nonnegative, row-stochastic, and has strictly positive stationary measure `blockVec π S`! That makes `exists_kacPoisson_coboundary_eq_const` a **30-line pure linear-algebra corollary** of existing `DATG.Core.StationaryQuadratic` declarations!

2. **Unidirectional 3-Block Biregular Closure & $D(v, r, m, h)$ Analytic Bound (new `DATG.Targets.CH.ThreeBlockStationary`):**
   - `unidirectional_threeBlock_stationaryQuad_lt_one` (Theorem B.2 Part 2: `nlinarith` on Case 1 `max p ≤ 2/3` and Case 2 `p01 = 2/3 + δ`);
   - `unidirectional_threeBlock_weightedCH_three` (Theorem B.2 Part 3: block averaging + `SignedSupport.minimal_support_sub_allOnes_primal_dual_eq` + `StationaryQuadratic.minimal_support_load_stationaryQuad_sub_one_ge_inv_mass`);
   - `privatePeriphery_threeBlock_stationaryQuad_lt_one` (Theorem B.3 Part 2: 12-line `linarith`/`nlinarith` formalization of `w_1 > 5/9`, `Group_1 > 0`, `Group_2 > 0`).

---

## Appendix — Verification Output Summary (`verify_carbon1.py`)

Running:
```bash
python3 -u -B -W error tools/audit_zero_float.py studies/targets/ch/carbon1_uhp_surgery_and_schur_ch3/verify_carbon1.py
```
produces:
- `[AST PASS]`: `14,177` AST nodes, `0` floats, `0` `/`, stdlib-only.
- `Suite 1`: 3-way many-gate transfer equivalence verified on `519` pairs; 6-vertex 2-gate counterexample, 7-vertex certified 2-gate witness, simultaneous transition-digraph law, and diameter contraction verified.
- `Suite 2`: Prefix acyclicity (`125` backward balls), universal union-mass & $N_{\mathrm{pack}}$ monotonicity (`1,310` subsets), overlapping 2-branch trap (`N_pack = 1` vs. naive sum `3`), trap-free Cayley circulants, and 9-vertex out-prime Global Wall A witness verified.
- `Suite 3`: Trap-free `QFree(3)` family $\mathcal{G}_{3, r}$ (`17 < 18` at $d = 6$, `25 < 27` at $d = 9$), 16-vertex irreducible $(G^*, w^*, R^*)$ (`0` legal reducing transfers), Split-Gate Cross-Return Gadget ($q = 4, 5, 6$), and Twin-Parent Forward-Depth Jump Gadget verified.
- `Suite 4`: Chain-1/Chain-2 diagonal conjugacy, stationary reward conservation, Crabtree–Haynsworth reward tower, 2-cut separator branch additivity, and constructive Kac–Poisson M-matrix potential verified.
- `Suite 5`: Exhaustive $n = 4, 5$ positive-load scan; 9v $C_4[H, 1, 1, 1]$ (`g_hat_{0,1,4,7}[4] = -418893/338792668`); 11v SBA $C_4[G_8, 1^3]$ (`S = {2, 9}` negative independent pair); unidirectional 3-block (`360` quotients + 24v Case-2 `C = 6185365/9006001 < 1`); private-periphery $D(v, r, m, h)$ (`5,428` positive-load tuples, `max C = 923315965/1003133388 < 1`, 20v `min(y) = -7/26 < 0`, `g_hat_X = 38/9`); pigeonhole refutation of Astra #120 $M_*$ (`p12 + p20 = 775/768 > 1`); directed-bridge quotient `C = 555116/555025 > 1` (`C - 1 = 91/555025`, `sigma = 114/107`, `S/Lam = 6853/159430`); and 30v $\mathbb{Z}_{10}$ 3-orbit circulant `C = 711099326/712937405 < 1`.
- `[RUN PASS]`: exit `0`, `0` warnings, `0` `__pycache__`.
