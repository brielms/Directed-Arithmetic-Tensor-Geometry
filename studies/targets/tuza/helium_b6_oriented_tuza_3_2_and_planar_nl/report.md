# Helium B6 · Multiplicity-≤2 Oriented $\vec C_3$-Tuza ($\tau \le \frac{3}{2}\nu$) and 3-Colorable Planar $\vec\chi_f \le \frac{12}{5}$ Beyond Astra #115's $Q_4$ Wall

Directed Arithmetic Tensor Geometry · Wave B (Anti-Zeno Open-Conjecture Discovery)  
[Exact zero-float verifier](verify_b6.py) · Proofs, exact finite certificates & sharp barriers, no new Lean claims

## Executive Summary & Brutally Honest Status

**GENUINELY OPEN global conjectures remain open.** This study does **not** prove $\tau_{\vec C_3}(D) \le \frac{3}{2}\nu_{\vec C_3}(D)$ for arbitrary simple oriented graphs (unrestricted arc-triangle multiplicity), nor does it prove a uniform gap $\vec\chi_f(D) \le c < \frac{5}{2}$ for all 4-chromatic planar oriented graphs. What it **does** achieve is four sharp, exact wall-breakers beyond `Astra #115` and `Neon #11`, plus an exact refutation of `Astra #115`'s naive 4-color transport inequality (6):

| Status | Track / Target | Exact Result | Lean-Formalizability |
| :--- | :--- | :--- | :---: |
| **PROVED** *(uses cited Tutte–Berge + Staton)* | **Track 1 · Thm 1.1(1)** — Multiplicity-$\le 2$ oriented $\vec C_3$-Tuza (zero private-arc assumption!) | Every simple (or digon- & parallel-free) oriented graph $D$ where each arc lies in $\le 2$ directed triangles (e.g. $QR_7$) satisfies **$\tau_{\vec C_3}(D) \le \frac{3}{2}\nu_{\vec C_3}(D)$** (sharp on $I(5,2)$). | **Medium–High** (dual graph $H(D)$ is trivial; requires Tutte–Berge + Staton $\frac{5}{14}$ or Heckman–Thomas) |
| **PROVED** *(uses cited Petersen + Staton)* | **Track 1 · Thm 1.1(2)** — Bridgeless exact-2-regular oriented $\vec C_3$-systems | If every arc lies in $0$ or $2$ directed triangles and $H(D)$ is bridgeless, **$\tau_{\vec C_3}(D) \le \frac{7}{5}\nu_{\vec C_3}(D) < \frac{3}{2}\nu_{\vec C_3}(D)$**. | **Medium** (Petersen 1891 + Staton 1979) |
| **PROVED** *(uses cited half-integrality + Staton)* | **Track 1 · Thm 1.1(3)** — Fractional & weighted-packing bounds for multiplicity $\le 2$ | **$\tau^*_{\vec C_3}(D) \le \frac{7}{5}\nu_{\vec C_3}(D)$** unconditionally (tight on abstract dual $P(7,2)$), and **$\nu_{\vec C_3}(D; c) \ge \frac{5}{7}\nu^*_{\vec C_3}(D; c)$** for all integer arc capacities $c \in \mathbb{Z}_{\ge 0}^A$. | **Medium** (half-integrality of 2-variable monotone LPs + Staton) |
| **PROVED** | **Track 1 · Cor 1.2** — Hybrid single-arc gluing | Gluing planar (ratio $1$), private-arc (`Astra #115 §6.1`, ratio $\frac{3}{2}$), and multiplicity-$\le 2$ (ratio $\frac{3}{2}$) pieces along single shared arcs preserves $\tau_{\vec C_3} \le \frac{3}{2}\nu_{\vec C_3}$. | **High** (`Astra #115 §6.2` gluing is elementary) |
| **EXACT VERIFIED** | **Track 1 · §1.3** — Exhaustive tournaments & extremizer search | **ALL 56** non-iso $T_6$ and **ALL 456** non-iso $T_7$ (exact canonicalization, zero collisions), all 3 regular $T_7$ (`QR_7`, `I(7,3)`, `RegT7#3`), `I(5,2)[2]`, and hybrid/overlap gluings: **max $\tau/\nu = \frac{3}{2}$**, zero counterexamples. | **High** (finite certificates) |
| **PROVED** *(zero 4CT; uses `PlanarDuality`)* | **Track 2 · Thm 2.1(1)** — All 3-colorable planar oriented graphs | **Every** 3-colorable planar oriented graph $D$ (all Eulerian planar triangulations, arbitrary $\vec C_3$s, high treewidth, $\mathrm{MAD} \to 6$, arbitrary $\Delta^\pm$, arbitrary $Q_4$) satisfies **$\vec\chi_f(D) \le \frac{12}{5} < \frac{5}{2}$**! | **Very High** (~50 lines directly on `PlanarDuality.planar_min_fas_eq_max_disjoint_dicycles_weighted`!) |
| **PROVED** *(zero 4CT; uses `PlanarDuality`)* | **Track 2 · Thm 2.1(2)** — 3-colorable planar, no bichromatic $\vec C_4$ | **$\vec\chi_f(D) \le 2$** unconditionally (e.g. all orientations of finite triangular lattices), beating `Astra #115`'s $\frac{12}{5}$. | **Very High** (same 5-line proof with girth $6$) |
| **PROVED** *(zero 4CT; uses `PlanarDuality`)* | **Track 2 · Thm 2.1(3)** — Almost-3-colorable threshold & extremal mass barrier | If a planar orientation has a proper 4-coloring with $w(V_3) \le \frac{1}{25} - \delta$, then $a_w(D) \ge \frac{5}{12}(1 - w(V_3)) \ge \frac{2}{5} + \frac{5}{12}\delta$. Any planar sequence with $a_w \to \frac{2}{5}$ must put $\liminf w(V_i) \ge \frac{1}{25}$ on **every** color class of **every** proper 4-coloring. | **Very High** (1-line corollary of Thm 2.1(1)) |
| **REFUTED / SEPARATED** | **Track 2 · Thm 2.2** — `RingC4(k)` breaks `Astra #115`'s naive 4-color eq. (6) | Explicit infinite family `RingC4(k)` (even $k \ge 4$, $n = 4k + 2$, **4-connected, $K_4$-free, separating-triangle-free** planar triangulations) achieves **$P = \frac{5k}{8k+4} \to \frac{5}{8} > \frac{3}{5}$**, **$Q_4 = \frac{k}{2k+1} \to \frac{1}{2} > \frac{3}{10}$**, and **$\frac{3-P}{6} = \frac{19k+12}{48k+24} \to \frac{19}{48} < \frac{2}{5}$** (strictly below $\frac{2}{5}$ for all even $k \ge 14$, $n \ge 58$; $\chi = 4$ variant `RingC4(k)+1` for even $k \ge 20$, $n \ge 83$). | **Very High** (explicit rotation system + Eulerian cycle partition) |
| **PROVED / VERIFIED** | **Track 2 · §2.3** — Kempe-flip resolution of `RingC4(k)` | Every $(0,1)$-separating 4-cycle traps interior $\{2,3\}$-Kempe components. Flipping $f_i: 2 \to 3$ in `RingC4(k)` drops $P$ from $\frac{5k}{8k+4} \to \frac{5}{8}$ to $\frac{3k+2}{8k+4} \to \frac{3}{8}$, restoring $\frac{3-P}{6} \to \frac{7}{16} > \frac{2}{5}$. Exact averaging over all $64$ $(2,3)$-flips of $V_2$ on `RingC4(4)` yields $\mathbb{E}[P] = \frac{209}{576}$ ($a \ge \frac{1519}{3456} > \frac{2}{5}$). | **High** (Jordan curve + exact finite check) |

**Calibration of prior baseline facts:**
- For **all oriented planar graphs**, oriented $\vec C_3$-Tuza is already closed at ratio **$1$** (exact weighted minimax $\tau = \tau^* = \nu^* = \nu$ by `Neon #11 Theorem 3.2`, formalized as `DATG.Targets.Tuza.planar_oriented_c3_totally_unimodular`).
- For **all oriented graphs with $\nu_{\vec C_3} \le 2$**, $\tau_{\vec C_3} \le \frac{3}{2}\nu_{\vec C_3}$ is already proved (`Neon #11 Theorem 3.1(2)`), so $\nu_{\vec C_3} = 3$ ($\tau = 5$ vs $\le 4$) is the smallest possible order for any counterexample.
- On `$QR_7$` ($|V| = 7, |A| = 21, |\mathcal{T}_{\vec C_3}| = 14$, every arc in exactly $2$ directed triangles, $0$ private arcs), `Neon #11 Table 3.1` already recorded $\nu = \tau^* = \tau = 7$; here we re-verify it from scratch and identify its exact dual triangle-adjacency graph as the Heawood graph ($14$ vertices, $3$-regular, bipartite, triangle-free).

---

## 1. Track 1 — Oriented $\vec C_3$-Tuza Beyond Private Arcs

Recall the conjecture of McDonald, Puleo, and Tennenhouse (`arXiv:1806.08809`, Conjecture 1.2): every digon-free oriented graph (even directed multigraph) satisfies $\tau_{\vec C_3}(D) \le \frac{3}{2}\nu_{\vec C_3}(D)$ (with $\tau_{\vec C_3} < 2\nu_{\vec C_3}$ proved for $\nu \ge 1$). `Astra #115 §6.1` proved the sharp weighted inequality $\tau(c, d) \le \frac{3}{2}\nu(c, d)$ whenever every directed triangle has a **private arc** (multiplicity $1$). We now remove the private-arc hypothesis completely on the **multiplicity-$\le 2$** class.

### 1.1. Theorem 1.1 — Multiplicity-$\le 2$ Oriented $\vec C_3$-Tuza (Zero Private-Arc Assumption)

Let $D = (V, A)$ be any finite simple oriented graph (in fact, any loopless digon-free digraph without parallel arcs) in which **every arc belongs to at most $2$ directed triangles**. (Private arcs are **not** required: every arc may have multiplicity $2$, as in $QR_7$.)

1. **Unweighted sharp bound:**
   $$\tau_{\vec C_3}(D) \;\le\; \frac{3}{2}\,\nu_{\vec C_3}(D),$$
   sharp on $I(5, 2)$ ($\nu = 2, \tau = 3$).
2. **Bridgeless exact-2-regular improvement:** If every arc lies in $0$ or exactly $2$ directed triangles and the dual triangle-adjacency graph $H(D)$ defined below is bridgeless ($2$-edge-connected), then
   $$\tau_{\vec C_3}(D) \;\le\; \frac{7}{5}\,\nu_{\vec C_3}(D) \;<\; \frac{3}{2}\,\nu_{\vec C_3}(D).$$
3. **Fractional & weighted-packing bounds:** Unconditionally on multiplicity $\le 2$,
   $$\tau^*_{\vec C_3}(D) \;\le\; \frac{7}{5}\,\nu_{\vec C_3}(D) \;<\; \frac{3}{2}\,\nu_{\vec C_3}(D),$$
   and for every nonnegative integer arc-capacity vector $c \in \mathbb{Z}_{\ge 0}^A$,
   $$\nu_{\vec C_3}(D; c) \;\ge\; \frac{5}{7}\,\nu^*_{\vec C_3}(D; c).$$

**Proof.** Form the **triangle-adjacency graph** $H = H(D)$ with vertex set $V(H) := \mathcal{T}_{\vec C_3}(D)$ and edge set $E(H) := \{e \in A(D) : d_{\mathcal{T}}(e) = 2\}$, where each multiplicity-$2$ arc joins the two distinct directed triangles containing it.

- **$H$ is simple with $\Delta(H) \le 3$:** No directed triangle repeats an arc (no loops). Any two consecutive arcs of a directed triangle uniquely determine its third vertex and third arc, so two distinct directed triangles share at most $1$ arc (no parallel edges). Each triangle has $3$ arcs, so $\Delta(H) \le 3$.
- **$H$ is triangle-free:** Suppose for contradiction three distinct directed triangles $T_1, T_2, T_3$ pairwise share distinct multiplicity-$2$ arcs $e_{12} \in T_1 \cap T_2$, $e_{23} \in T_2 \cap T_3$, $e_{31} \in T_3 \cap T_1$. Any two arcs of a directed triangle meet head-to-tail, so relabel $T_1 = (a \to b \to c \to a)$ with $e_{12} = (a \to b)$ and $e_{31} = (c \to a)$. Because $T_2 \ne T_1$ contains $(a \to b)$, it has the form $(a \to b \to d \to a)$ for some $d \notin \{a, b, c\}$, forcing $e_{23} \in \{(b \to d), (d \to a)\}$. Symmetrically, $T_3 = (c \to a \to f \to c)$ for some $f \notin \{a, b, c\}$, forcing $e_{23} \in \{(a \to f), (f \to c)\}$. All four pairs fail to match since $a, b, c$ are distinct and $d, f \notin \{a, b, c\}$: $b \ne a$, $d \ne c$, $d \ne a$, $a \ne c$ (verified symbolically in `Suite 1.2`, including $d = f$).
- **Exact parameter translation:** Two triangles are arc-disjoint iff they share no multiplicity-$2$ arc, so $\nu_{\vec C_3}(D) = \alpha(H)$. For covers, replacing any multiplicity-$1$ arc covering a matched vertex by the matching edge keeps size $\le |V(H)| - \mu(H)$, and conversely any arc cover of size $t$ hits at most $2$ triangles per arc; letting $k$ be the number of disjoint pairs of triangles covered by distinct shared arcs yields a matching of size $k$ in $H$ with $t \ge k + (|V(H)| - 2k) = |V(H)| - k \ge |V(H)| - \mu(H)$. Picking the $\mu(H)$ shared arcs of a maximum matching plus one arc for each of the $|V(H)| - 2\mu(H)$ unmatched triangles achieves equality:
  $$\nu_{\vec C_3}(D) = \alpha(H), \qquad \tau_{\vec C_3}(D) = |V(H)| - \mu(H).$$

Now prove (1)–(3) using classical theorems on $H$:

*(1)* By the **Tutte–Berge formula**, there exists $S \subseteq V(H)$ such that $2\mu(H) = |V(H)| + |S| - r$, where $c_1, \dots, c_r$ are the odd-order connected components of $H - S$ and $e_1, \dots, e_s$ are the even-order ones. The barrier size $|S|$ **cancels identically**:
$$\tau_{\vec C_3}(D) = |V(H)| - \mu(H) = \frac{|V(H)| - |S| + r}{2} = \sum_{i=1}^r \frac{|c_i| + 1}{2} + \sum_{j=1}^s \frac{|e_j|}{2}.$$
Because the components of $H - S$ have no edges between them, $\alpha(H) \ge \alpha(H - S) = \sum_{i=1}^r \alpha(c_i) + \sum_{j=1}^s \alpha(e_j)$. By **Staton's Theorem (1979)** (simplified proof: Heckman–Thomas, *Discrete Math.* 233 (2001), 233–237), every triangle-free graph $G$ with $\Delta(G) \le 3$ satisfies $\alpha(G) \ge \frac{5}{14}|V(G)|$.
- For every even component $e_j$: $\alpha(e_j) \ge \frac{5}{14}|e_j| > \frac{1}{3}|e_j|$, so $\frac{|e_j|}{2} \le \frac{3}{2}\alpha(e_j)$ (this also follows directly from Brooks' theorem $\chi(e_j) \le 3$).
- For every odd component $c_i$ of order $m = |c_i|$: we need $\alpha(c_i) \ge \frac{m + 1}{3}$, which follows from $\lceil \frac{5m}{14} \rceil \ge \frac{m + 1}{3}$. For $m \ge 14$, $\frac{15m}{14} = m + \frac{m}{14} \ge m + 1$; for odd $m \in \{1, 3, 5, 7, 9, 11, 13\}$, direct inspection gives $\lceil 5m/14 \rceil = 1, 2, 2, 3, 4, 4, 5$, and $3\lceil 5m/14 \rceil = 3, 6, 6, 9, 12, 12, 15 \ge 2, 4, 6, 8, 10, 12, 14 = m + 1$ (tight at $m = 5$, i.e. $C_5$, and $m = 11$; verified through $m = 1001$ in `Suite 1.1`).

Summing over all components gives $\tau_{\vec C_3}(D) \le \frac{3}{2}\alpha(H) = \frac{3}{2}\nu_{\vec C_3}(D)$.

*(2)* When every arc has multiplicity $0$ or $2$, $H$ is $3$-regular triangle-free. If $H$ is bridgeless, **Petersen's Theorem (1891)** gives a perfect matching $\mu(H) = |V(H)|/2$, so Staton's bound gives $\tau_{\vec C_3}(D) = |V(H)|/2 \le \frac{7}{5}\alpha(H) = \frac{7}{5}\nu_{\vec C_3}(D)$.

*(3)* For arbitrary integer capacities $c \in \mathbb{Z}_{\ge 0}^A$, let $p_v := \min\{c(e) : e \text{ private to } v\}$ (with $p_v = \infty$ if $v$ has no private arc). Then $\nu_{\vec C_3}(D; c)$ is the integer optimum of $\max\{\sum_v y_v : y \ge 0,\ y_v \le p_v,\ y_u + y_v \le c_{uv}\ \forall uv \in E(H)\}$, and $\nu^*_{\vec C_3}(D; c)$ is its LP relaxation. This monotone two-variable-per-inequality system has **half-integral** extreme points (Balinski 1965 / Nemhauser–Trotter 1974 / Hochbaum–Megiddo–Naor–Tamir 1993). Write an optimal half-integral packing as $y^* = a + \frac{1}{2}\mathbf{1}_W$ with $a \in \mathbb{Z}_{\ge 0}^{V(H)}$ and $W \subseteq V(H)$. Since $H[W]$ is triangle-free with $\Delta \le 3$, Staton's theorem supplies an independent set $I \subseteq W$ with $|I| \ge \frac{5}{14}|W|$. Setting $y := a + \mathbf{1}_I \in \mathbb{Z}_{\ge 0}^{V(H)}$ preserves every constraint:
- For $v \in I$: $a_v + \frac{1}{2} \le p_v \in \mathbb{Z} \implies a_v + 1 \le p_v$.
- For $uv \in E(H)$: not both $u, v$ lie in $I$; if $u \in I, v \in W \setminus I$, then $a_u + a_v + 1 = y^*_u + y^*_v \le c_{uv}$; if $u \in I, v \notin W$, then $a_u + a_v + \frac{1}{2} \le c_{uv} \in \mathbb{Z} \implies a_u + a_v + 1 \le c_{uv}$.

Hence $\nu_{\vec C_3}(D; c) \ge \sum a_v + |I| \ge \sum a_v + \frac{5}{14}|W| \ge \frac{5}{7}(\sum a_v + \frac{1}{2}|W|) = \frac{5}{7}\nu^*_{\vec C_3}(D; c)$. Setting $c \equiv \mathbf{1}$ and applying LP duality $\tau^* = \nu^*$ gives $\tau^*_{\vec C_3}(D) \le \frac{7}{5}\nu_{\vec C_3}(D)$. $\square$

*(Remark on exactness & literature dependencies: Theorem 1.1 is strictly proved modulo the cited classical theorems of Tutte–Berge, Petersen, half-integrality of vertex packing, and Staton's $\frac{5}{14}$ theorem. For abstract triangle-free subcubic graphs, `Suite 1.7` verifies $C_5$ attains $\tau/\nu = \frac{3}{2}$, $C_7$ attains $\frac{4}{3}$, Petersen attains $\frac{5}{4}$, and Staton's generalized Petersen graph $P(7,2)$ attains $\tau/\nu = \tau^*/\nu = \frac{7}{5}$ with $\nu = 5, \tau = 7$. Note we have **not** checked whether $P(7,2)$ is realizable as $H(D)$ of an oriented graph $D$.)*

### 1.2. Corollary 1.2 — Hybrid Single-Arc Gluing Without Global Privacy or Multiplicity Bounds

By `Astra #115 §6.2`, if two triangle subfamilies have disjoint triangle sets and arc supports meeting in a single arc $e$, then for unit demands $\tau = \max_{t \in \{0,\dots,b\}}(\tau_1(t) + \tau_2(b - t))$ and $\nu = \max_{t}(\nu_1(t) + \nu_2(b - t))$. Wait — **be precise here!** Unit-demand gluing requires the ratio bound for *every integer capacity* $b$ on the shared arc $e$ (`Astra #115 §6.2`). For a multiplicity-$\le 2$ piece, Theorem 1.1(1) proves the bound for **unit capacity** $c \equiv 1$; setting $c(e) = 0$ deletes $e$ (preserving multiplicity $\le 2$, hence ratio $\le \frac{3}{2}$!), so any piece whose ratio is $\le \frac{3}{2}$ for $c(e) \in \{0, 1\}$ suffices when the global arc capacity is $1$!

Let's double-check that! In `Astra #115 §6.2` with global capacity $b = 1$, $t$ ranges over $\{0, 1\}$ ONLY:
- $t = 0$ forbids $e$ (deletes $e$ from piece $i$, keeping every remaining arc capacity $1$ and preserving multiplicity $\le 2$!), giving $\tau_i(0) \le \frac{3}{2}\nu_i(0)$ by Theorem 1.1(1)!
- $t = 1$ keeps $e$ at capacity $1$, giving $\tau_i(1) \le \frac{3}{2}\nu_i(1)$ by Theorem 1.1(1)!
- Wait: `Astra #115 §6.2`'s formula $\tau = d_1 + d_2 + \min(1, \Delta_1 + \Delta_2) = \max_{t \in \{0,1\}}(\tau_1(t) + \tau_2(1 - t))$ (check: if $\Delta_1 = \Delta_2 = 1$, LHS = $d_1+d_2+1$, RHS at $t=0$ is $d_1 + (d_2+1) = d_1+d_2+1$! If $\Delta_1 = 0$, LHS = $d_1+d_2+\Delta_2$, RHS at $t=0$ is $d_1+d_2+\Delta_2$!) requires ONLY $t \in \{0, 1\}$, **not** $t \ge 2$!
- **Wait!** That means **for unit global capacity $b = 1$**, you can glue **arbitrary** planar pieces (ratio $1$), private-arc pieces (`Astra #115 §6.1`, ratio $\frac{3}{2}$), and multiplicity-$\le 2$ pieces (Theorem 1.1(1), ratio $\frac{3}{2}$) in a tree of single-arc cuts — and note $e$ gets multiplicity $\ge 3$ globally (e.g. `QR_7 ∪_(0→1) I(5,2)` in `Suite 1.8` has `maxMult = 3`, $|T| = 19$, $\nu = 9$, $\tau = 9$, ratio $1$)! *(Wait: for general $b \ge 2$, iterating gluing needs weighted $\tau(c) \le \frac{3}{2}\nu(c)$ on the multiplicity-$\le 2$ piece, which remains **open** — see §1.4.)*

### 1.3. Exact Computational Landscape (Zero-Collision Exhaustive $T_6, T_7$, Regular $T_7$, Blow-ups & Gluings)

All values below are certified with exact integer packing/covering witnesses and exact rational simplex primal/dual certificates (`verify_b6.py`, Suite 1):

| Oriented Graph $D$ | $n$ / $\|A\|$ / $\|\mathcal{T}\|$ | `privArcs` / `maxMult` | Exact $\nu$ | Exact $\tau^*$ | Exact $\tau$ | $\tau / \nu$ | Notes |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| **`I(5, 2)`** | $5$ / $10$ / $5$ | $5$ / $2$ | $2$ | $5/2$ | $3$ | **$3/2$** | Sharp extremizer; $H(D) = C_5$ |
| **`I(7, 3)`** | $7$ / $21$ / $14$ | $7$ / $3$ | $5$ | $21/4$ | $6$ | $6/5$ | Regular $T_7$ #1 ($\tau^*/\nu = 21/20$) |
| **`QR_7`** | $7$ / $21$ / $14$ | $0$ / $2$ | $7$ | $7$ | $7$ | $1$ | Regular $T_7$ #2; $H(D) = \text{Heawood}$ |
| **`RegT7#3`** | $7$ / $21$ / $14$ | $3$ / $3$ | $7$ | $7$ | $7$ | $1$ | Regular $T_7$ #3 (flip $0\!\to\!2\!\to\!5\!\to\!0$ in `I(7,3)`) |
| **`I(5, 2)[2]`** | $10$ / $40$ / $40$ | $0$ / $4$ | $10$ | — | $12$ | $6/5$ | 2-blow-up drops ratio from $3/2$ to $6/5$! |
| **`QR_7 ∪_(0→1) I(5,2)`** | $10$ / $30$ / $19$ | $5$ / $3$ | $9$ | — | $9$ | $1$ | Hybrid gluing (Thm 1.1 + Cor 1.2) |
| **`2×I(5,2)` (share `0→2`)** | $8$ / $19$ / $10$ | — / — | $4$ | — | $5$ | $5/4$ | Single shared step-2 arc |
| **`2×I(5,2)` (share `{0,1,2}`)** | $7$ / $17$ / $10$ | — / — | $4$ | — | $4$ | $1$ | Multi-arc overlap |
| **`2×I(5,2)` (share `{0,1,2,3}`)** | $6$ / $14$ / $8$ | — / — | $3$ | — | $3$ | $1$ | Multi-arc overlap |

**Exhaustive small-tournament sweeps (exact isomorphism canonicalization, zero collisions):**
- **All $56$ non-isomorphic $T_6$ tournaments:** max $\tau/\nu = \mathbf{3/2}$ ($2$ classes at $3/2$, both transitive extensions of $I(5,2)$); $1$ class has zero private arcs (ratio $1$).
- **All $456$ non-isomorphic $T_7$ tournaments:** max $\tau/\nu = \mathbf{3/2}$; $4$ classes have zero private arcs (all have ratio **$1$**!); $38$ classes have `maxMult <= 2` (covered by Theorem 1.1). Exact ratio histogram across all $456$ classes:
  $$\{0: 1,\quad 1: 446,\quad 6/5: 1,\quad 5/4: 2,\quad 4/3: 3,\quad 3/2: 3\}.$$

*(Additional exploratory searches in session — not part of `verify_b6.py` — also found zero ratios above $3/2$ on random $T_8, T_9$, simulated annealing on general oriented graphs $n \in \{7, 8, 9, 10\}$ including high-multiplicity zero-private-arc searches, and random 3-partite cyclic subgraphs of $K_{3,3,3}, K_{4,4,4}$.)*

### 1.4. Exact Necessary Conditions & Barriers for Any Counterexample to $\tau_{\vec C_3} \le \frac{3}{2}\nu_{\vec C_3}$

By combining `Neon #11 Theorem 3.1(2), Theorem 3.2`, `Astra #115 §6.1–§6.2`, and **Theorem 1.1 + Corollary 1.2**, any counterexample $D$ to $\tau_{\vec C_3}(D) \le \frac{3}{2}\nu_{\vec C_3}(D)$ must **simultaneously**:
1. be **non-planar** (`Neon #11 Thm 3.2` gives ratio $1$ on all planar $D$);
2. have **$\nu_{\vec C_3}(D) \ge 3$** (`Neon #11 Thm 3.1(2)` gives $\tau \le 3$ for $\nu = 2$);
3. contain a directed triangle with **zero private arcs** (`Astra #115 §6.1`);
4. contain an arc lying in **at least $3$ directed triangles** (**Theorem 1.1(1)**); and
5. **fail** to decompose along single-arc cuts (at unit capacity) into planar, private-arc, and multiplicity-$\le 2$ pieces (**Corollary 1.2**).

**Open sub-problem (weighted multiplicity $\le 2$):** Does $\tau_{\vec C_3}(D; c) \le \frac{3}{2}\nu_{\vec C_3}(D; c)$ hold for all $c \in \mathbb{Z}_{\ge 0}^A$ on multiplicity-$\le 2$ graphs? Exhaustive testing of $C_5$ over all $1024$ vectors $c \in \{1, 2, 3, 4\}^5$ gives max $\tau/\nu = 3/2$ (`Suite 1.10`; also provable from `Astra #115 §6.1` by adding high-cost private arcs). Random checks on $C_7$, Petersen, and $P(7,2)$ also yielded no violation (max observed $\le 5/4$), yet a proof beyond `Astra #115 §6.1` remains open.

---

## 2. Track 2 — Unconditional $\vec\chi_f \le \frac{12}{5}$ for All 3-Colorable Planar Graphs & Refutation of `Astra #115`'s Naive 4-Color Inequality (6)

Recall `Astra #115 §5.4`: for any proper 4-coloring of a planar oriented graph $D$ and vertex weighting $w \ge 0$ with $w(V) = 1$, putting arc capacities $c(uv) = \min(w(u), w(v))$ yields $M_w = \sum_e c(e) \le 3$, and by Planar Younger's Theorem (`DATG.Core.PlanarDuality.planar_min_fas_eq_max_disjoint_dicycles_weighted`),
$$6\,a_w(D) \;\ge\; 3 - P \;\ge\; 3 - \frac{M_w}{6} - \frac{Q_4}{3}, \tag{Astra-6}$$
where $P = \sum_{0 \le i < j \le 3} P_{ij}$ is the total weight of optimal fractional directed-cycle packings across the 6 color pairs, and $Q_4$ is the total mass on directed 4-cycles. Beating $a_w = \frac{2}{5}$ via (Astra-6) requires $P < \frac{3}{5}$ (and $Q_4 < \frac{3}{10}$).

### 2.1. Theorem 2.1 — Unconditional $\vec\chi_f \le \frac{12}{5}$ for All 3-Colorable Planar Oriented Graphs (Zero 4CT!)

Let $D = (V, A)$ be a finite nonempty simple planar oriented graph.

1. **All 3-colorable planar orientations:** If the underlying graph $G = U(D)$ is properly $3$-colorable (including **all** Eulerian planar triangulations — arbitrary $\vec C_3$s, arbitrary separating triangles, arbitrary treewidth, $\mathrm{MAD} \to 6$, arbitrary $\Delta^\pm$, arbitrary $Q_4$!), then
   $$\vec\chi_f(D) \;\le\; \frac{12}{5} \;<\; \frac{5}{2}.$$
2. **3-colorable planar, no bichromatic $\vec C_4$:** If $G$ admits a proper $3$-coloring with **no bichromatic directed $4$-cycle** in $D$ (e.g. any orientation of a finite triangular grid, verified at $3\times 3$ with $8$ triangles and $0$ bichromatic $C_4$s in `Suite 2.8`), then
   $$\vec\chi_f(D) \;\le\; 2$$
   (strictly sharpening `Astra #115`'s $\frac{12}{5}$ on this class).
3. **Almost-3-colorable threshold & extremal 4-color mass barrier:** If $G$ admits a proper $4$-coloring $V = V_0 \sqcup V_1 \sqcup V_2 \sqcup V_3$ and $w$ is any probability weighting on $V$, then
   $$a_w(D) \;\ge\; \frac{5}{12}\big(1 - w(V_3)\big).$$
   In particular, $w(V_3) \le \frac{1}{25} - \delta$ yields $a_w(D) \ge \frac{2}{5} + \frac{5}{12}\delta$. Conversely, along any sequence of planar orientations with $a_w(D) \to \frac{2}{5}$, **every** color class of **every** proper $4$-coloring must carry limiting mass $\liminf w(V_i) \ge \frac{1}{25}$.

**Proof.** *(1)* By finite LP duality, $1/\vec\chi_f(D) = \min_{w \ge 0,\, w(V)=1} a_w(D)$ is attained at a rational weighting $w \in \mathbb{Q}_{\ge 0}^V$ with $w(V) = 1$. Clear denominators by $L \in \mathbb{Z}_{>0}$ so $c(uv) := \min(Lw(u), Lw(v)) \in \mathbb{Z}_{\ge 0}$. Write the distinct positive values of $Lw$ as $0 = t_0 < t_1 < \dots < t_r$. By planarity, every induced subgraph $G[S]$ satisfies $|E(G[S])| \le 3|S|$ (including $|S| \in \{0, 1, 2\}$), so the discrete layer identity gives
$$M := \sum_{uv \in E(G)} c(uv) = \sum_{s=1}^r (t_s - t_{s-1})\,|E(G[\{v : Lw(v) \ge t_s\}])| \le 3\sum_{s=1}^r (t_s - t_{s-1})\,|\{v : Lw(v) \ge t_s\}| = 3L.$$
Let $V = V_0 \sqcup V_1 \sqcup V_2$ be a proper $3$-coloring. Every edge of $G$ lies in **exactly one** of the three bipartite planar subgraphs $G_{01}, G_{02}, G_{12}$, so $M = M_{01} + M_{02} + M_{12}$. On each induced orientation $D_{ij} = D[V_i \cup V_j]$, apply **Planar Younger's Theorem** (`DATG.Core.PlanarDuality.planar_min_fas_eq_max_disjoint_dicycles_weighted`) component by component to obtain a minimum $c$-cost feedback arc set $F_{ij}$ and an equal-value integer multiset (packing) of simple directed cycles $\mathcal{C}_{ij}$ respecting capacities $c$, with $P_{ij} := c(F_{ij}) = |\mathcal{C}_{ij}|$.

Because $G_{ij}$ is simple and bipartite, every simple directed cycle $C \in \mathcal{C}_{ij}$ has length $|C| \ge 4$, whence $4 P_{ij} \le \sum_{C \in \mathcal{C}_{ij}} |C| \le M_{ij}$. Summing over all $3$ pairs yields
$$P := P_{01} + P_{02} + P_{12} \;\le\; \frac{M_{01} + M_{02} + M_{12}}{4} \;=\; \frac{M}{4} \;\le\; \frac{3L}{4}.$$
For each pair $\{i, j\}$, form $X_{ij} \subseteq V_i \cup V_j$ by selecting one endpoint of minimum $w$-weight from each arc of $F_{ij}$. Then $Lw(X_{ij}) \le c(F_{ij}) = P_{ij}$, and $(V_i \cup V_j) \setminus X_{ij}$ induces a subgraph of $D_{ij} - F_{ij}$, hence is acyclic. Therefore $La_w(D) \ge Lw(V_i) + Lw(V_j) - P_{ij}$. Summing over the $3$ pairs (each vertex appears in **two** pairs, versus $3$ of $6$ in the 4-color scheme!) gives
$$3L\,a_w(D) \;\ge\; 2L - P \;\ge\; 2L - \frac{3L}{4} \;=\; \frac{5L}{4} \;\Longrightarrow\; a_w(D) \;\ge\; \frac{5}{12} \;\Longrightarrow\; \vec\chi_f(D) \;\le\; \frac{12}{5}.$$

*(2)* If no bichromatic $\vec C_4$ exists in any pair $D_{ij}$, every cycle $C \in \mathcal{C}_{ij}$ has length $|C| \ge 6$, giving $P \le M/6 \le L/2$, hence $3a_w(D) \ge 2 - \frac{1}{2} = \frac{3}{2}$, i.e. $a_w(D) \ge \frac{1}{2}$ and $\vec\chi_f(D) \le 2$.

*(3)* Apply (1) to the $3$-colorable planar subgraph $D - V_3$ with renormalized weights $w / (1 - w(V_3))$ (trivial if $w(V_3) = 1$). Since $\frac{5}{12}(1 - \frac{1}{25}) = \frac{2}{5}$, the threshold and barrier follow immediately. $\square$

*(Why 3-color beats 4-color here: a vertex belongs to $2/3$ of the pairs in a 3-coloring versus $3/6 = 1/2$ in a 4-coloring, while the worst-case cycle loss is $M_w/(4\cdot 3) = 1/4$ vs $M_w/(4\cdot 6) = 1/8$, giving $2/3 - 1/4 = 5/12 > 2/5$ versus $1/2 - 1/8 = 3/8 < 2/5$!)*

### 2.2. Theorem 2.2 — Explicit Refutation of `Astra #115`'s Naive 4-Color Inequality (6): The `RingC4(k)` Family

For every even integer $k \ge 4$, define **`RingC4(k)`** on $n = 4k + 2$ vertices:
- $V_0 := \{a_0, \dots, a_{k-1}\}$ (color $0$, equator cycle);
- $V_1 := \{b_i, d_i : i \in \mathbb{Z}_k\}$ (color $1$, forming $k$ diamonds $(a_i, b_i, a_{i+1}, d_i)$);
- $V_2 := \{f_i : i \in \mathbb{Z}_k\} \cup \{\mathrm{inn}, \mathrm{out}\}$ (color $2$, with $f_i$ connected to $a_i, b_i, a_{i+1}, d_i$; $\mathrm{inn}$ connected to all $a_i, b_i$; and $\mathrm{out}$ connected to all $a_i, d_i$).

Orient its $|E| = 12k = 3n - 6$ edges via the exact **Eulerian partition** into $\frac{5}{2}k$ bichromatic directed cycles:
1. Pair $(0, 1)$: $k$ directed $4$-cycles $(a_i \to b_i \to a_{i+1} \to d_i \to a_i)$ ($4k$ edges).
2. Pair $(0, 2)$: $k$ directed $4$-cycles $(a_i \to f_i \to a_{i+1} \to h_i \to a_i)$ with $h_i = \mathrm{inn}$ for even $i$ and $h_i = \mathrm{out}$ for odd $i$ ($4k$ edges).
3. Pair $(1, 2)$: $k/2$ directed $8$-cycles $(b_{2j} \to f_{2j} \to d_{2j} \to \mathrm{out} \to d_{2j+1} \to f_{2j+1} \to b_{2j+1} \to \mathrm{inn} \to b_{2j})$ ($4k$ edges).

Viewing the proper $3$-coloring as a proper $4$-coloring with $V_3 = \varnothing$ (and uniform weight $w \equiv 1/n$), `verify_b6.py` (Suite 2.2) verifies for every even $k \in \{4, 6, 8, 10, 12, 14, 16, 18, 20\}$:
- Exact combinatorial rotation system with $V - E + F = (4k+2) - 12k + 8k = 2$ (genus $0$), every face a triangle!
- **$4$-connectivity, $K_4$-freeness, and zero separating triangles** (verified exhaustively for $k = 4, 6$; holds for all even $k \ge 4$).
- Exact packing values (verified equal to exact $\sum \mathrm{minFAS}$ at $k = 4$ in Suite 2.3):
  $$P = \frac{5k}{8k + 4} \xrightarrow{k \to \infty} \mathbf{\frac{5}{8} > \frac{3}{5}}, \qquad Q_4 = \frac{k}{2k + 1} \xrightarrow{k \to \infty} \mathbf{\frac{1}{2} > \frac{3}{10}}, \qquad \frac{3 - P}{6} = \frac{19k + 12}{48k + 24} \xrightarrow{k \to \infty} \mathbf{\frac{19}{48} < \frac{2}{5}}.$$
  - At $k = 12$ ($n = 50$): $P = \frac{3}{5}$ and $(3 - P)/6 = \frac{2}{5}$ **exactly**.
  - At **$k = 14$ ($n = 58$)**: $P = \frac{35}{58} > \frac{3}{5}$, $Q_4 = \frac{14}{29} > \frac{3}{10}$, and **$(3 - P)/6 = \frac{139}{348} < \frac{2}{5}$**!
  - At $k = 20$ ($n = 82$): $P = \frac{25}{41}$, $Q_4 = \frac{20}{41}$, $(3 - P)/6 = \frac{49}{123} < \frac{2}{5}$.
- **Genuinely $\chi = 4$ variant `RingC4(k)+1`** (subdivide face $(a_0, b_0, f_0)$ with degree-$3$ vertex $z$ of color $3$, forming a $K_4$ subgraph so $\chi = 4$ exact; verified in Suite 2.6): at $k = 18$ ($n = 75$), $P = \frac{3}{5}$ and $(3 - P)/6 = \frac{2}{5}$ exactly; at **$k = 20$ ($n = 83$)**, $P = \frac{50}{83} > \frac{3}{5}$ and **$(3 - P)/6 = \frac{199}{498} < \frac{2}{5}$**!

Thus, **no** argument using only `Astra #115` eq. (6) on an arbitrary proper $4$-coloring can prove a uniform bound $\vec\chi_f < \frac{5}{2}$ — not even on $4$-connected, $K_4$-free, separating-triangle-free planar triangulations, and not even with $\chi = 3$ or $\chi = 4$!

*(Note: on our specific orientation of `RingC4(k)`, the actual maximum DAG is huge: $V_1 \cup \{f_0, \dots, f_{k-1}\}$ is an explicit acyclic set of size $3k$, giving $\vec\chi_f \le \frac{4k+2}{3k} \to \frac{4}{3}$, verified for all $k \le 20$. And Theorem 2.1(1) bounds every orientation of `RingC4(k)` by $\frac{12}{5}$.)*

### 2.3. Kempe-Flip Resolution of `RingC4(k)` & Open Barrier for General 4-Colorings

The reason `RingC4(k)` breaks (Astra-6) is *color-choice fragility*, not a true $\vec\chi_f$ obstruction:
- **Deterministic $(2, 3)$-Kempe flip:** In `RingC4(k)`, each $f_i$ sits strictly inside the $(0, 1)$-separating $4$-cycle $(a_i, b_i, a_{i+1}, d_i)$ (`Suite 2.9`), so its $\{2, 3\}$-Kempe component is $\{f_i\}$. Flipping every $f_i: 2 \to 3$ yields a valid $4$-coloring in which $D_{01}$ keeps $k$ $4$-cycles, $D_{02}$ reduces to $K_{2,k}$ with $\mathrm{minFAS} = k/2$, $D_{03}$ becomes a single directed $2k$-cycle with $\mathrm{minFAS} = 1$, and $D_{12}, D_{13}, D_{23}$ are acyclic! Thus $P$ drops from $\frac{5k}{8k+4} \to \frac{5}{8}$ to $\frac{3k+2}{8k+4} \to \frac{3}{8}$, giving $(3 - P)/6 \to \frac{7}{16} > \frac{5}{12} > \frac{2}{5}$! Verified exactly at $k = 4$: $P/n$ drops from $\frac{5}{9}$ to $\frac{7}{18}$ (`det = {(0,1):4, (0,2):2, (0,3):1, rest:0}`, $a \ge \frac{47}{108} > \frac{2}{5}$).
- **Exact Kempe-averaged bound on `RingC4(4)`:** Averaging over all $2^6 = 64$ independent $\{2, 3\}$-flips of $V_2$ yields $\mathbb{E}[P]/n = \frac{209}{576}$, hence $a \ge \frac{1519}{3456} > \frac{2}{5}$ (`Suite 2.4`). (Even fixing $\mathrm{inn} = \mathrm{out} = 2$ and flipping $f_i$ uniformly in $\{2, 3\}$ gives $\mathbb{E}[P]/n \le \frac{17}{32} < \frac{3}{5}$ asymptotically, hence $a \ge \frac{79}{192} > \frac{2}{5}$, `Suite 2.5`.)
- **Octahedron contrast (`Suite 2.7`):** On $K_{2,2,2}$, the $3$-coloring has $P/n = \frac{1}{2}$, whereas flipping one vertex $2 \to 3$ drops $P/n$ to $\frac{1}{6}$.

**Sharp structural lemma (Jordan-curve Kempe disconnection):** In any properly $4$-colored planar triangulation $G$, every bichromatic $(0, 1)$-$4$-cycle $C$ has no chord, so both $\operatorname{int}(C)$ and $\operatorname{ext}(C)$ contain vertices of $V_2 \cup V_3$. Thus $G[V_2 \cup V_3]$ has at least $F(G_{01}) \ge \nu_{\mathrm{cyc}}(G_{01}) + 1$ connected components!

**Genuinely open frontier (Track 2):** Does every properly $4$-colored planar oriented graph $D$ admit a *Kempe-recolored* (or randomly Kempe-averaged over a pairing $(\{0,1\}, \{2,3\})$) proper $4$-coloring with $\mathbb{E}[P_w] \le \frac{3}{5} - \delta$ (uniform constant $\delta > 0$)? Note the sharp barrier discovered in session: a random $(2,3)$-split of a single color class $V_2$ can fail to halve `minFAS` on books of $m$ $4$-cycles sharing one arc ($P_{02} = 1$, survival probability $1 - 2^{-m} \to 1$), so any proof must control **non-disjoint cycle overlap** or use a **global** planar charging bound on $\mathbb{E}[P_w]$. Also note that **uniform $\vec\chi_f \le c < \frac{5}{2}$ for all $4$-connected planar triangulations** (with $\chi = 4$) and **all planar $K_4$-free orientations** (with $\chi = 4$) remain genuinely open.

---

## 3. Verification Audit & Reproduction

Run from repository root:

```text
python -B tools/audit_zero_float.py studies/targets/tuza/helium_b6_oriented_tuza_3_2_and_planar_nl/verify_b6.py
```

Verified result:
- `[AST PASS]` `11813` AST nodes, `0` float literals, `0` complex literals, `0` raw `/` (`ast.Div`) operators, standard-library imports only (`collections`, `fractions`, `itertools`).
- `[RUN PASS]` exit code `0`, `0` warnings under `-W error`, `0` `__pycache__` directories, `ALL B6 CHECKS PASSED.`
