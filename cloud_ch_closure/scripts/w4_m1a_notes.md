# W4-M1A Proof Notes & Lean 4.35 Blueprint: All-Order Tournament Closures, Exact `WeightedBCCT` & `F_good/F_bad` Structural Reductions, Sharp Fisher/Heuristic Separations, & Complete Blowup Equivalences for `Oriented` & `A_asym`-Dominated Digraphs

**Author:** W4-M1A-TOURN (Wave-4 Mission 1 — Prong 1A: Pure-Tournament Proof Construction & Blowup Equivalences)  
**Branch:** `cloud/ch-closure` (strictly isolated under `cloud_ch_closure/scripts/w4_m1a_*`; zero modifications to any pre-existing repository or Wave-1/2/3 file)  
**Pure-Stdlib Zero-Float Verification Suite:** [`w4_m1a_verify_exact.py`](file:///home/antigravity/brielms/Directed-Arithmetic-Tensor-Geometry/cloud_ch_closure/scripts/w4_m1a_verify_exact.py) (passes `python3 -u -B -W error tools/audit_zero_float.py`: `12,411` AST nodes, `0` floats, `0` `/`, `0` warnings, `0` `__pycache__`)

---

## Executive Summary of Theorems & Exact Separations

| Result | Scope | Headline Statement | Proof Mechanism & Certification |
|---|---|---|---|
| **Theorem 1 ($\delta^+(T) \le 4$ Single-Vertex `T1_only` Closure)** | **ALL** finite unweighted tournaments of **ANY** order $n$ with $\delta^+(T) \le 4$ (**Corollary: ALL $n \le 10$ unweighted tournaments — $9.73 \times 10^6+$ classes!**) | Every unweighted tournament with minimum out-degree $\delta^+(T) \le 4$ has a **single vertex** $u \in V$ ($p = e_u$, pure Type-1 Hall matching on $(N^+(u), N^-(u))$) certifying full `UniversalCoupledCFZ(T, 1)`. | Pure 20-line arithmetic + Hall proof: $r \ge \lceil (m+1)/2 \rceil$ isolates exactly two failure modes at $v_0$ ($m=3,r=2$ exact equality & $m=4,r=3$ forcing $X \cong T_4, e(Y,Z) \ge 4$), both switching to a source-led neighbor $a \in N^+(v_0)$ with $d^+(a) = \delta^+$. Certified on all `530` $n \le 7$ classes + extremal Mode-1/2 hosts ($n = 12..15$). |
| **Theorem 2 (All-Order Real-Weighted Sink-Arc Cycle & Locally Transitive Closure)** | **ALL** orders $n$, **ALL** real weights $w \ge 0$ | Whenever $D_{\mathrm{sink}}(T) := \{(u,v) \in E(T) : N^+(u) \cap N^+(v) = \emptyset\}$ contains a directed cycle $C$ of length $L$ (or $T$ has a sink), **uniform $p = \frac{1}{L}\mathbf{1}_C$ with pure rank-1 Type-2 cycle flow $h(v_r, v_{r+1}) = \frac{1}{L}$** certifies full real-weighted `UniversalCoupledCFZ(T, w)` (**weight-independent $p$!**). **Corollary:** closes **ALL locally out-sink & locally transitive tournaments** (even non-regular & non-VT!). | 3-line pure algebra (`N^+(v_{r+1}) \subseteq N^-(v_r)`). Certified on non-regular locally transitive $n = 6..15$ AND exhaustively closes `1/1` ($n=3$), `1/1` ($n=4$), `5/6` ($n=5$), `27/35` ($n=6$), `228/353` ($n=7$) of all SC tournaments! |
| **Theorem 3 (All-Order Real-Weighted $T$-Transitively-Closed $m=1$ & Exact `WeightedBCCT` Bridge)** | **ALL** finite tournaments $T$, **ALL** real weights $w \ge 0$ | For any reflexive $B \subseteq T$ with $B^2 \cap T \subseteq B$, $\exists u \in V,\ \operatorname{cfzRow}(T, B, w, u) \le 0$. For **arbitrary** $B \subseteq T$, $\Phi_B(w, T) = \sum_v w_v w(K_2(v))$ and $\Phi_{B^T}(w, T^T) = \sum_v w_v w(K_1(v))$ identically, giving unconditional residual bounds via `WeightedBCCT.residual_energy_le_of_tournament`. | 4-line reduction to `WeightedBCCT.exists_real_weighted_snc_nonneg` (`(B^2)^\circ(u) \setminus B^\circ(u) \subseteq K_B(u)`), plus exact boundary-pair reindexing. |
| **Theorem 4 (`F_good/F_bad` Girth-$\ge 5$ Reduction, Regular Block Super-Expansion, & Unweighted $T_{11}^{\mathrm{reg}}$ Uniform Single-Cycle Closure)** | **ALL** unweighted tournaments & **ALL** $k$-regular tournaments ($n = 2k+1$) | Splitting any $F \subseteq E(T)$ into $F_{\mathrm{good}} \sqcup F_{\mathrm{bad}}$ ($F_{\mathrm{bad}} := \{(a,b) \in F : (b,a) \notin N_1(F) \cup N_2(F)\}$): (1) $F_{\mathrm{bad}}$ has **girth $\ge 5$** (no $C_3$, no $C_4$); (2) $(N_1(F_{\mathrm{bad}}) \cup N_2(F_{\mathrm{bad}})) \cap F_{\mathrm{good}}^T = \emptyset$; (3) on every $k$-regular tournament, $|N_1(F_{\mathrm{bad}})| > \frac{1}{2}|F_{\mathrm{bad}}|$, $|N_2(F_{\mathrm{bad}})| > \frac{1}{2}|F_{\mathrm{bad}}|$, and every complete block $F = A \times B$ ($|A|=m_1,|B|=m_2$) satisfies $|Y| \ge \frac{m_1+m_2}{2}$ and $|N_1(F)| + |N_2(F)| \ge 2|F|$ (AM-GM!). On unweighted $T_{11}^{\mathrm{reg}}$, uniform $p = \frac{1}{11}\mathbf{1}$ closes via a **single 5-cycle** $h = \frac{1}{22}\mathbf{1}_{(0\to 7\to 2\to 6\to 10\to 0)}$ (`Euler-factT2`) even though `unif T1_only` and `unif T2_only` BOTH fail by exact $+\frac{1}{11}$! | Pure elementary arc-counting + exact rational certificate on $T_{11}^{\mathrm{reg}}$. |
| **Theorem 5 (Complete Exact Fisher & Heuristic Separation Hierarchy + `Euler-factT2` Frontier)** | Exact zero-float rational witnesses | Exhaustive census of all `530` unweighted tournaments $n = 3..7$: `0/530` failures for `UnivCFZ`, `factT2`, `T1_only`, `q_sink`, `min_outdeg_unif`. **Exact refutations:** `q_src` at $n = 3$ ($T_3, +2$) & $n = 4$ (unique SC $T_4, +1/3$); **`q_sink` at $n = 9$ (`T_9 = obs6[1^5, T_4]`, exact $+1/9$, beating Wave 3's $n = 10$!)**; unweighted `T1_only` at **`T_36 = obs6^op[T_11,T_7,T_3,T_3,T_9,T_3]`** (all 36 vertices fail, certified by `Euler-factT2` lift); $z$-median order at $n = 6$ (`T6_med`, unique max $6$ across all `720` perms, `row[5] = +4/5`); $z$-Fisher games `M_z` ($+9/7$) & `M_{z+y}` ($+107/820$) on unweighted $T_{10}$. **Sharpest surviving conjecture:** **`Euler-factT2`** (circulation $h_{\mathrm{out}} = h_{\mathrm{in}}$, free $p \ge 0$): `0/150` failures on weighted tournaments + exact single-cycle certificates on `obs6^op` ($p = [1,0,15,5,1,0]/22$), `T11_reg`, and `T_36`! | Independently certified in `w4_m1a_verify_exact.py`. |
| **Theorem 6 (Complete Blowup Equivalence & Obstruction Matrix: `I_m`, `T_m`, `K_m`)** | **ALL** `Oriented`, `A_asym`-Dominated, `Tournament`, `General Reflexive`, & `Girth > q` digraphs | **Independent-Set Blowup $A[I_m]$** gives exact fiber-constant row identity AND **unweighted $\iff$ real-weighted** equivalence simultaneously for **Oriented**, **`A_asym`-Dominated** (digons allowed!), **General Reflexive**, and **Girth $> q$**. **Transitive-Tournament Blowup $A[T_m]$** gives exact row identity with `liftZeroZ` on ALL reflexive $A$ (even $F \neq \emptyset$ and digons!), **breaks** exact row equality under `A_asym`-Dominated (`liftOneZ` forced on intra-fiber arcs, giving exact shift `row(i, r) = row_base(i) + (m_i - 1 - r)` — breaking `SNC_2` on $C_4[T_{[2,1,1,1]}]$ and creating $C_3$ on digon $K_2[T_{[2,1]}]$ — yet STILL preserving `min_row == min_base`!). **Digon-Clique Blowup $A[K_m]$** preserves `A_asym`-Dominated & Semi-Complete ($F = \emptyset$) while breaking `Oriented`. | Complete algebraic proof + Lean 4.35 blueprint for `OrientedAndAsymUnivCFZ.lean` + exact certification across 12 hosts. |

---

## 1. Theorem 1 — Unweighted $\delta^+(T) \le 4$ Single-Vertex `T1_only` Closure (All Orders $n$, Closing All $n \le 10$ Unconditionally)

### Lemma 1.1 (Universal Min-Outdegree Arc-Counting Lower Bound)
Let $T = (V, \to)$ be any finite unweighted tournament with minimum out-degree $\delta := \delta^+(T) = \min_{v \in V} d^+(v)$, and let $v_0 \in V$ satisfy $d^+(v_0) = \delta$. For any nonempty subset $X \subseteq N^+(v_0)$ of size $m = |X| \ge 1$, let $Y := N^+(X) \cap N^-(v_0)$ and $r := |Y|$. Then:
$$r \;\ge\; \Bigl\lceil \frac{m + 1}{2} \Bigr\rceil.$$
Moreover, equality $\sum_{x \in X} d^+(x) = \binom{m}{2} + m(\delta - m) + m r$ holds iff every $x \in X$ has $d^+(x) = \delta$, $X \to (N^+(v_0) \setminus X)$ completely, and $X \to Y$ completely.

**Proof.** Every $x \in X$ has $d^+(x) \ge \delta$ and can beat only vertices in $X \setminus \{x\}$, $N^+(v_0) \setminus X$ (size $\delta - m$), and $Y$ (size $r$). Summing over $x \in X$:
$$\delta m \;\le\; \sum_{x \in X} d^+(x) \;\le\; \binom{m}{2} + m(\delta - m) + m r \;=\; \delta m + m\Bigl(r - \frac{m + 1}{2}\Bigr).$$
Dividing by $m > 0$ gives $r \ge \frac{m + 1}{2}$, hence $r \ge \lceil (m+1)/2 \rceil$ since $r \in \mathbb{Z}$. $\square$

### Theorem 1 (Exact $\delta^+(T) \le 4$ Single-Vertex Closure)
Every finite unweighted tournament $T$ of **any** order $n \ge 1$ with $\delta^+(T) \le 4$ has a **single vertex** $u \in V$ whose out-neighborhood $N^+(u)$ matches injectively into $N^-(u)$ along forward arcs of $T$. Consequently, $p = e_u$ (pure Type-1 Hall-flow certificate) unconditionally certifies $\operatorname{UniversalCoupledCFZ}(T, \mathbf{1})$.

**Proof.** Let $\delta := \delta^+(T) \le 4$, and pick any $v_0 \in V$ with $d^+(v_0) = \delta$. By Hall's Marriage Theorem on the bipartite graph $(N^+(v_0), N^-(v_0))$ (with edge $b \to k$), $p = e_{v_0}$ certifies $\operatorname{UniversalCoupledCFZ}(T, \mathbf{1})$ unless some nonempty $X \subseteq N^+(v_0)$ ($|X| = m \le \delta$) has $|Y| = r < m$ where $Y := N^+(X) \cap N^-(v_0)$. By Lemma 1.1:
- For $m = 1$: $r \ge 1 = m$ (never fails).
- For $m = 2$: $r \ge 2 = m$ (never fails).
- Thus **if $\delta \le 2$**, Hall already holds at $v_0$!
- **Case $\delta = 3$:** The unique possible violation at $v_0$ is $m = 3, r = 2$ ($X = N^+(v_0) = \{a, b, c\}$, $Y = \{y_1, y_2\}$ with $y_1 \to y_2$, $Z := N^-(v_0) \setminus Y$). Since $\binom{3}{2} + 3 \cdot 2 = 9 = 3 \cdot 3$, Lemma 1.1 forces **exact equality**: $d^+(a) = d^+(b) = d^+(c) = 3$, $X$ is a directed 3-cycle ($a \to b \to c \to a$), $X \to Y$ completely, and $Z \to X \cup \{v_0\}$ completely. Inspect $a$ ($d^+(a) = 3$, $N^+(a) = \{b, y_1, y_2\}$):
  - $b \to c \in N^-(a)$ and $y_2 \to v_0 \in N^-(a)$.
  - Since $y_2$ loses to $\{a, b, c, y_1\}$ and $d^+(y_2) \ge 3$, $y_2$ can beat only $v_0$ outside $Z$, so $y_2$ beats at least $2$ vertices $z_1, z_2 \in Z \subseteq N^-(a)$!
  - Thus $|N^+(N^+(a)) \cap N^-(a)| \ge |\{c, v_0, z_1, z_2\}| = 4 \ge 3$, while $m \in \{1, 2\}$ hold automatically at $a$ since $d^+(a) = 3 = \delta$. Hence **$p = e_a$ wins!**
- **Case $\delta = 4$:** By Lemma 1.1 ($r \ge \lceil(m+1)/2\rceil$), the only possible violations at $v_0$ are:
  - **Failure Mode 1 ($m = 3, r = 2$):** $X = \{a, b, c\} \subseteq N^+(v_0)$, $N^+(v_0) \setminus X = \{d\}$, $Y = \{y_1, y_2\}$ ($y_1 \to y_2$), $Z := N^-(v_0) \setminus Y$. Since $\binom{3}{2} + 3 \cdot 1 + 3 \cdot 2 = 12 = 4 \cdot 3$, Lemma 1.1 forces **exact equality**: $d^+(a) = d^+(b) = d^+(c) = 4$, $X \cong C_3$ ($a \to b \to c \to a$), $X \to \{d, y_1, y_2\}$ completely, and $Z \to X \cup \{v_0\}$ completely. Inspect $a$ ($d^+(a) = 4$, $N^+(a) = \{b, d, y_1, y_2\}$):
    1. $m \in \{1, 2\}$ hold automatically ($d^+(a) = \delta = 4$).
    2. $m = 4$: $b \to c \in N^-(a)$ and $y_2 \to v_0 \in N^-(a)$. Since $y_2$ loses to $\{a, b, c, y_1\}$, $y_2$ beats at most $\{v_0, d\}$ outside $Z$; as $d^+(y_2) \ge 4$, $y_2$ beats at least $2$ vertices $z_1, z_2 \in Z \subseteq N^-(a)$, giving $|N^+(N^+(a)) \cap N^-(a)| \ge |\{c, v_0, z_1, z_2\}| = 4$!
    3. $m = 3$: Any failing 3-subset $X' \subseteq N^+(a)$ would (by the equality argument above) have to be a directed $C_3$ beating the 4th vertex of $N^+(a)$. Since $b \to \{d, y_1, y_2\}$ completely, $b$ is a source of $N^+(a)$, so no 3-subset containing $b$ is a $C_3$, and $\{d, y_1, y_2\}$ does not beat $b$.
    Hence **$p = e_a$ wins!**
  - **Failure Mode 2 ($m = 4, r = 3$):** $X = N^+(v_0)$ ($|X| = 4$), $Y = N^+(X) \cap N^-(v_0)$ ($|Y| = 3$), $Z := N^-(v_0) \setminus Y$ ($Z \to X \cup \{v_0\}$).
    1. $X$ cannot have a sink $x^*$ (else $d^+(x^*) \le 0 + |Y| = 3 < 4$), so $X$ is strongly connected and hence isomorphic to the unique SC 4-tournament $T_4$ with score sequence $(1, 1, 2, 2)$: label $X = \{x_0, x_1, x_2, x_3\}$ with $x_0 \to \{x_1, x_2\}$, $x_1 \to x_2$, $x_2 \to x_3$, $x_3 \to \{x_0, x_1\}$.
    2. Since $d_X^+(x_1) = d_X^+(x_2) = 1$ and $d^+(x_i) \ge 4$, we get $d^+(x_1) = d^+(x_2) = 4$ AND $x_1 \to Y$, $x_2 \to Y$ completely!
    3. Similarly $d_X^+(x_0) = d_X^+(x_3) = 2$ implies each of $x_0, x_3$ beats at least $2$ vertices of $Y$, so $e(X, Y) \ge 3 + 3 + 2 + 2 = 10$ and $e(Y, X) \le 12 - 10 = 2$.
    4. Summing out-degrees over $Y$ ($|Y| = 3$):
       $$12 \;\le\; \sum_{y \in Y} d^+(y) \;=\; \binom{3}{2} + 3 + e(Y, X) + e(Y, Z) \;\le\; 8 + e(Y, Z) \;\implies\; e(Y, Z) \ge 4.$$
       Since each $z \in Z$ receives at most $|Y| = 3$ arcs from $Y$, $|N^+(Y) \cap Z| \ge 2$!
    5. Inspect $x_1$ ($d^+(x_1) = 4 = \delta$, $N^+(x_1) = \{x_2\} \cup Y$):
       - $m \in \{1, 2\}$ hold automatically;
       - $m = 4$: $x_2 \to x_3 \in N^-(x_1)$, $Y \to v_0 \in N^-(x_1)$, and $Y$ beats $\ge 2$ vertices $z_1, z_2 \in Z \subseteq N^-(x_1)$, giving $\ge 4$ distinct neighbors in $N^-(x_1)$!
       - $m = 3$: Since $x_2 \to Y$ completely, $x_2$ is a source of $N^+(x_1)$, ruling out any $C_3$ beating the 4th vertex!
    Hence **$p = e_{x_1}$ wins!** $\square$

### Corollary 1.2 (Unconditional Closure of All Unweighted Tournaments on $n \le 10$ Vertices)
For any tournament $T$ on $n \le 10$ vertices, $\delta^+(T) \le \lfloor (n - 1)/2 \rfloor \le 4$. Thus **every finite unweighted tournament on $n \le 10$ vertices** (all `9,733,056+` isomorphism classes on $n = 10$) satisfies single-vertex `T1_only` ($p = e_u$) and hence `UniversalCoupledCFZ(T, 1)` unconditionally! $\square$

---

## 2. Theorem 2 — All-Order Real-Weighted Sink-Arc Cycle & Locally Out-Sink / Locally Transitive Tournament Closure

Let $T = (V, \to)$ be any finite tournament. Define its **sink-arc subdigraph**:
$$D_{\mathrm{sink}}(T) \;:=\; \bigl\{(u, v) \in E(T) : N^+(u) \cap N^+(v) = \emptyset\bigr\}.$$
Equivalently, $(u, v) \in D_{\mathrm{sink}}(T)$ iff $v$ is a **sink** of the induced sub-tournament $T[N^+(u)]$ (i.e. $N^+(v) \subseteq N^-(u)$).

### Theorem 2 (3-Line Weight-Independent Pure-Type-2 Cycle Closure)
Suppose $T$ has either a global sink $s$ ($N^+(s) = \emptyset$) or a directed cycle $C = (v_0 \to v_1 \to \dots \to v_{L-1} \to v_0)$ ($L \ge 3$) in $D_{\mathrm{sink}}(T)$. Then for **every** nonnegative real weight vector $w : V \to \mathbb{R}_{\ge 0}$, setting $p := \frac{1}{L}\mathbf{1}_C$ and pure rank-1 Type-2 cycle flow
$$f_2\bigl((v_r, b),\ (v_{r+1}, b)\bigr) := \frac{1}{L} w_b \qquad \bigl(r \in \mathbb{Z}_L,\ b \in N^+(v_{r+1})\bigr)$$
is an exact `HallFlowCert(T, w, p)` (and directly gives $\sum_{r=0}^{L-1} \operatorname{univCFZRow}(T, w, z, v_r) \le 0$ for all $z \ge 0$), certifying **full real-weighted `UniversalCoupledCFZ(T, w)` with weight-independent $p$ and pure `T2_only` flow!**

**Proof.** For every $r \in \mathbb{Z}_L$ and every $b \in N^+(v_{r+1})$: since $(v_r, v_{r+1}) \in D_{\mathrm{sink}}(T)$, $b \notin N^+(v_r)$ and $b \neq v_r$ (as $v_r \to v_{r+1} \to b$ cannot have $b = v_r$ in a tournament), so $b \in N^-(v_r)$ and hence $(v_{r+1}, b) \in \Gamma^T_{v_r, b}$ (Type 2). Therefore:
$$\sum_{r=0}^{L-1} \operatorname{univCFZRow}(T, w, z, v_r) = \sum_{r=0}^{L-1}\left(\sum_{b \in N^+(v_{r+1})} w_b z(v_{r+1}, b) - \sum_{k \in N^-(v_r)} w_k \max_{e \in \Gamma^T_{v_r, k}} z(e)\right) \le 0,$$
because $N^+(v_{r+1}) \subseteq N^-(v_r)$ and $z(v_{r+1}, b) \le \max_{e \in \Gamma^T_{v_r, b}} z(e)$ term-by-term! $\square$

### Corollary 2.1 (ALL Locally Out-Sink & Locally Transitive Tournaments — All Orders, All Real Weights)
Every finite tournament $T$ of **any** order $n$ in which every nonempty out-neighborhood $T[N^+(u)]$ has a sink — in particular **every locally transitive tournament** and **every round/local tournament** (including arbitrarily non-regular, non-vertex-transitive tournaments!) — satisfies full real-weighted `UniversalCoupledCFZ(T, w)` unconditionally!

**Proof.** If $T$ has no sink, every vertex $u \in V$ has out-degree $\ge 1$ in $D_{\mathrm{sink}}(T)$, so following outgoing arcs in $D_{\mathrm{sink}}(T)$ yields a directed cycle by pigeonhole, closing $T$ by Theorem 2. $\square$

*(Exhaustive coverage on all SC tournaments $n = 3..7$: Theorem 2 closes `1/1` at $n=3$, `1/1` at $n=4$, `5/6` at $n=5$, `27/35` at $n=6$, and `228/353` at $n=7$ with weight-independent $p$!)*

---

## 3. Theorem 3 — All-Order Real-Weighted $T$-Transitively-Closed $m = 1$ Theorem & Exact `WeightedBCCT` Bridge

Let $T = (V, \to)$ be any finite reflexive tournament, $w : V \to \mathbb{R}_{\ge 0}$, and $B \subseteq T$ any reflexive subrelation. Define the Type-1 and Type-2 covered in-neighborhoods at $v \in V$:
$$K_1(v) := \{k \in N_T^-(v) : \exists x,\ v \xrightarrow{B} x \xrightarrow{T} k\}, \quad K_2(v) := \{k \in N_T^-(v) : \exists x,\ v \xrightarrow{T} x \xrightarrow{B} k\}, \quad K_B(v) := K_1(v) \cup K_2(v).$$

### Theorem 3A (Exact `WeightedBCCT` Energy Identities for Arbitrary $B \subseteq T$)
For every finite tournament $T$, every reflexive $B \subseteq T$, and every $w : V \to \mathbb{R}_{\ge 0}$, with `WeightedBCCT`'s pair energy $\Phi_A(w, H) := \sum_{v \in V} w_v \, w((v H) A \setminus v H)$ and left-Galois residual $A \backslash H$:
1. $\Phi_B(w, T) = \sum_{v \in V} w_v \, w(K_2(v))$, hence $\Phi_B(w, B \backslash T) \le \sum_{v \in V} w_v \, w(K_2(v))$.
2. $\Phi_{B^T}(w, T^T) = \sum_{v \in V} w_v \, w(K_1(v))$, hence $\Phi_{B^T}(w, B^T \backslash T^T) \le \sum_{v \in V} w_v \, w(K_1(v))$.

**Proof.** (1) For each $v \in V$, $(v T) B \setminus v T = \{k \notin v T : \exists x \in v T,\ B(x, k)\} = K_2(v)$ since $T$ is a tournament (so $k \notin v T \iff k \in N_T^-(v)$). (2) In $(B^T, T^T)$, $(v, k) \in \mathrm{boundaryPairs}(B^T, T^T) \iff T(v, k) \land k \neq v \land \exists x,\ T(x, v) \land B(k, x)$, so swapping $(v, k) \mapsto (k, v)$ maps $\mathrm{boundaryPairs}(B^T, T^T)$ bijectively onto $\{(k, v) : v \in K_1(k)\}$ preserving $w_v w_k = w_k w_v$. Both inequalities then follow immediately from `WeightedBCCT.residual_energy_le_of_tournament` ($T \in \mathrm{Ext}(B)$ and $T^T \in \mathrm{Ext}(B^T)$ are tournament extensions!). $\square$

### Theorem 3B (All-Order Real-Weighted $T$-Transitively-Closed $m = 1$ Closure)
If $B \subseteq T$ is **transitively closed inside $T$** ($B^2 \cap T \subseteq B$, i.e., $u \xrightarrow{B} x \xrightarrow{B} v \land u \xrightarrow{T} v \implies u \xrightarrow{B} v$), then for **every** $w : V \to \mathbb{R}_{\ge 0}$,
$$\exists u \in V,\qquad \operatorname{cfzRow}(T, B, w, u) = w(B^\circ(u)) - w(K_B(u)) \;\le\; 0.$$

**Proof (4 lines).** Since $B \subseteq T$ and $T$ is antisymmetric, $B$ is a reflexive oriented relation. By `WeightedBCCT.exists_real_weighted_snc_nonneg`, $\exists u \in V$ with $w(B^\circ(u)) \le w((B^2)^\circ(u) \setminus B^\circ(u))$. For every $k \in (B^2)^\circ(u) \setminus B^\circ(u)$, we have $k \neq u$, $\neg B(u, k)$, and $\exists x,\ B(u, x) \land B(x, k)$. Because $B^2 \cap T \subseteq B$ and $\neg B(u, k)$, we must have $\neg T(u, k)$, hence $T(k, u)$ as $T$ is a tournament. Since $B \subseteq T$, $k \in K_1(u) \cap K_2(u) \subseteq K_B(u)$. Thus $(B^2)^\circ(u) \setminus B^\circ(u) \subseteq K_B(u)$, giving $w(B^\circ(u)) \le w(K_B(u))$. $\square$

---

## 4. Theorem 4 — `F_good / F_bad` Girth-$\ge 5$ Reduction, Regular Product-Block Super-Expansion, & Unweighted $T_{11}^{\mathrm{reg}}$ Uniform Single-Cycle Closure

Let $T = (V, \to)$ be any unweighted tournament and $F \subseteq E(T)$ any subset of forward arcs. Define $N_1(F) := \{(a, c) \in E(T)^T : \exists b,\ (a, b) \in F \land b \to c\}$ and $N_2(F) := \{(c, b) \in E(T)^T : \exists a,\ (a, b) \in F \land c \to a\}$. Partition $F = F_{\mathrm{good}} \sqcup F_{\mathrm{bad}}$ where
$$F_{\mathrm{bad}} := \bigl\{(a, b) \in F : (b, a) \notin N_1(F) \cup N_2(F)\bigr\}, \qquad F_{\mathrm{good}} := F \setminus F_{\mathrm{bad}}.$$

### Theorem 4 (Structural Reduction for Uniform $p = \frac{1}{n}\mathbf{1}$ & Regular Tournaments)
1. **(Girth $\ge 5$ of $F_{\mathrm{bad}}$):** $F_{\mathrm{bad}}$ contains **no directed 3-cycle** and **no directed 4-cycle**.
   - *Proof:* If $v_0 \to v_1 \to v_2 \to v_0$ in $F_{\mathrm{bad}}$, then $(v_1, v_0) \in N_1(F)$, contradiction. If $v_0 \to v_1 \to v_2 \to v_3 \to v_0$ in $F_{\mathrm{bad}}$, then $(v_0, v_1) \in F_{\mathrm{bad}}$ and $(v_3, v_0) \in F$ imply $v_3 \to_T v_1$ (else $v_1 \to_T v_3 \to_F v_0 \implies (v_1, v_0) \in N_2(F)$); then $v_3 \to_T v_1 \to_F v_2 \to_T v_3$ gives $(v_3, v_2) \in N_2(F)$, contradicting $(v_2, v_3) \in F_{\mathrm{bad}}$! $\square$
2. **(Exact Disjointness):** $(N_1(F_{\mathrm{bad}}) \cup N_2(F_{\mathrm{bad}})) \cap F_{\mathrm{good}}^T = \emptyset$, and hence
   $$|N_1(F) \cup N_2(F)| \;\ge\; |F_{\mathrm{good}}| + |N_1(F_{\mathrm{bad}}) \cup N_2(F_{\mathrm{bad}})|.$$
   - *Proof:* If $(a, c) \in N_1(F_{\mathrm{bad}}) \cap F^T$, then $(c, a) \in F$ and $\exists b$ with $(a, b) \in F_{\mathrm{bad}}$ and $b \to_T c$, so $b \to_T c \to_F a \to_T b \implies (b, a) \in N_2(F)$, contradicting $(a, b) \in F_{\mathrm{bad}}$. Symmetrically $(c, b) \in N_2(F_{\mathrm{bad}}) \cap F^T \implies (b, a) \in N_1(F)$, contradiction. $\square$
3. **(Regular-Tournament Degree & AM-GM Product-Block Super-Expansion):** If $T$ is a $k$-regular tournament ($n = 2k + 1$), then:
   - $|N_1(F_{\mathrm{bad}})| \ge \frac{1}{2}|F_{\mathrm{bad}}| + \frac{1}{2}|V^+(F_{\mathrm{bad}})|$ and $|N_2(F_{\mathrm{bad}})| \ge \frac{1}{2}|F_{\mathrm{bad}}| + \frac{1}{2}|V^-(F_{\mathrm{bad}})|$ (by Lemma 1.1 applied at every $a \in V^+(F_{\mathrm{bad}})$ and on $T^T$ at every $b \in V^-(F_{\mathrm{bad}})$).
   - For **any** complete bipartite arc-block $F = A \times B \subseteq E(T)$ ($|A| = m_1, |B| = m_2$), letting $Y := \{y \notin A \cup B : \exists b \in B, a \in A,\ b \to y \to a\}$, $Z_1 := \{z \notin A \cup B \cup Y : A \to z\}$, $Z_2 := \{z \notin A \cup B \cup Y : z \to B\}$:
     - Out-degrees of $B$: $k m_2 \le \binom{m_2}{2} + m_2(|Y| + |Z_1 \setminus Z_2|)$;
     - Out-degrees of $A$: $k m_1 \ge \binom{m_1}{2} + m_1 m_2 + m_1 |Z_1 \setminus Z_2|$;
     - Subtracting gives **$|Y| \ge \frac{m_1 + m_2}{2}$**, hence by AM-GM:
       $$(|A| + |B|)\,|Y| \;\ge\; \frac{(m_1 + m_2)^2}{2} \;\ge\; 2 m_1 m_2 \;=\; 2 |F|!!$$
4. **(Unweighted $T_{11}^{\mathrm{reg}}$ Uniform Single-Cycle Closure):** Whereas weighted $T_{11}^{\mathrm{reg}}$ ($w = [7, 1^{10}]$) breaks uniform $p = \frac{1}{11}\mathbf{1}$ (Wave 3 Theorem 6), on **unweighted** $T_{11}^{\mathrm{reg}}$ ($w = \mathbf{1}$):
   - BOTH `unif T1_only` ($z = \mathbf{1}_{0 \to \{4,5,6\}}$) AND `unif T2_only` ($z = \mathbf{1}_{\{1,2,3\} \to 0}$) fail by exact $+\frac{1}{11}$;
   - YET **uniform $p = \frac{1}{11}\mathbf{1}$ STILL certifies full `UniversalCoupledCFZ(T_{11}^{\mathrm{reg}}, 1)`** via the **single directed 5-cycle** $h = \frac{1}{22}\mathbf{1}_{(0 \to 7 \to 2 \to 6 \to 10 \to 0)}$ (`Euler-factT2`, 56 exact rational Type-1 flow edges)!

---

## 5. Theorem 5 — Exact Unweighted Fisher/Heuristic Separation Hierarchy & the Sharpest Surviving Conjecture (`Euler-factT2`)

Exhaustive census of all `530` non-isomorphic unweighted tournaments on $n = 3..7$ (`2 + 4 + 12 + 56 + 456 = 530`, `396` SC): `0/530` failures for `UniversalCoupledCFZ`, `factT2`, `T1_only`, `q_sink`, `min_outdeg_unif`, and `min_out_antiking`. Every naive canonical heuristic and every $z$-dependent single-matrix/median-order rule is strictly separated by exact rational witnesses:

| Rule / Heuristic / Restriction | Verdict on Unweighted Tournaments | Exact Minimal Witness | Exact Payoff / Defect | Full Certificate |
|---|---|---|---|---|
| Fisher–Ryan `q_src` ($p^T(A-A^T) \ge 0$) | **REFUTED** | $T_3$ ($n=3$) & unique SC **$T_4$ ($n=4$)** | $T_3$: $+2$; **$T_4$: $+1/3$** ($q_{\mathrm{src}} = [\frac{1}{3},0,\frac{1}{3},\frac{1}{3}]$) | Theorem 1 ($p = e_1$) |
| Fisher sink `q_sink` ($(A-A^T)p \ge 0$) | **REFUTED** (0/530 on $n \le 7$, 0/906 on $n=8$) | **$T_9 = \mathrm{obs6}[1^5, T_4]$ ($n = 9$)** *(beats Wave 3's $n = 10$!)* | Exact **$+1/9$** (family `obs6[1^5, T_m]` has exact $\frac{m-3}{9}$) | Theorem 1 ($p = e_1$) |
| Single-vertex `T1_only` ($p = e_u$) | **REFUTED** (holds $\forall \delta^+ \le 4$, hence $\forall n \le 10$!) | **$T_{36} = \mathrm{obs6}^{\mathrm{op}}[T_{11},T_7,T_3,T_3,T_9,T_3]$ ($n=36, \delta^+=13$)** | ALL 36/36 vertices violate Hall on $(N^+(u), N^-(u))$ | Exact `Euler-factT2` lift (sinks of fibers!) |
| $z$-Weighted Median Order (`M1_wwz`) | **REFUTED** | 6v bottleneck **$T_{6,\mathrm{med}}$** ($z \in \{0, \frac{9}{10}, 1\}$) | Unique max score $6$ over all `720` perms ends at $v=5$, **`row[5] = +4/5`** | Theorem 1 |
| $z$-Fisher `M_z` & `M_{z+y}` | **REFUTED** | Unweighted **$T_{10} = \mathrm{obs6}[1^5, T_5]$** | `M_z`: exact **$+9/7$**; `M_{z+y}`: exact **$+107/820$** | Theorem 1 |
| **`Euler-factT2`** (circulation $h_{\mathrm{out}} = h_{\mathrm{in}}$, free $p \ge 0$) | **SURVIVED 100%!** (`150/150` weighted + `obs6^op` + `T11_reg` + `G11` + `T_36`) | Open all-tournament proof target! | `obs6^op` ($w=[14,9,4,3,11,4]$): single 4-cycle $h = \frac{1}{22}\mathbf{1}_{(0\to 2\to 3\to 4\to 0)}$, $p = [1,0,15,5,1,0]/22$! | Exact primal dualization: cycle-summed Type-2! |

**Why `Euler-factT2` is the sharpest surviving all-tournament target:** Wave 3 refuted `eulerT2` ONLY because it forced $h_{\mathrm{out}}(i) = p_i$ (zero Type-1 slack on $\mathrm{supp}(p)$!). Relaxing to a general circulation $h_{\mathrm{out}}(i) = h_{\mathrm{in}}(i)$ with free $p \ge 0$ (`Euler-factT2`) immediately closes `obs6^op` with a **single uniform 4-cycle**, unweighted `T11_reg` with a **single uniform 5-cycle**, `G11 = obs6^op[obs6, 1^5]`, `T_36`, and `150/150` random weighted tournaments! Its primal dualization is extraordinarily clean: $\min_i \operatorname{row}_i \le 0$ whenever $z(i, b) \le y(i, k)$ on 3-cycles and $\sum_{r=0}^{L-1} \sum_{k : v_{r+1} \to k \to v_r} w_k (z(v_{r+1}, k) - y(v_r, k)) \le 0$ around every directed cycle $C = (v_0 \to \dots \to v_{L-1} \to v_0)$!

---

## 6. Theorem 6 — Complete Unweighted $\iff$ Real-Weighted Blowup Equivalence & Obstruction Matrix (Ready for `OrientedAndAsymUnivCFZ.lean`)

Let $A$ be a reflexive relation on finite nonempty $V$, $m : V \to \mathbb{Z}_{>0}$, and $V' := \Sigma_{i \in V} \mathrm{Fin}(m_i)$. Define the three canonical fiber blowups $A[I_m]$ (independent set: $r = s$), $A[T_m]$ (transitive tournament: $r \le s$), and $A[K_m]$ (digon clique: $\mathrm{True}$) inside fibers, lifting $A(i, j)$ across distinct fibers $i \neq j$. Let `liftZeroZ z` set $z' = 0$ inside fibers and $z(i, j)$ across fibers; let `liftOneZ z` set $z' = 1$ inside fibers and $z(i, j)$ across fibers. Define **`A_asym`-Dominated `UniversalCoupledCFZ`**:
$$\operatorname{AsymDomUnivCFZ}(A, w) :\iff \forall z \in [0, 1]^{V \times V},\ \bigl(\forall a, b,\ A(a, b) \land \neg A(b, a) \implies z(a, b) = 1\bigr) \implies \exists i,\ \operatorname{univCFZRow}(A, w, z, i) \le 0.$$

### Theorem 6 (Exact Master Blowup Matrix)

| Blowup $A[H_m]$ | Exact Row Identity? | `row(i, r) >= base(i)` & `min == min`? | Preserves `Oriented`? | Preserves `Girth > q` ($q \ge 2$)? | Preserves `Tournament`? | Preserves `AsymDom` ($z \equiv 1$ on $E_{\mathrm{asym}}$)? |
|---|---|---|---|---|---|---|
| **`I_m`** (`liftZeroZ` or `liftZ`) | **YES (EXACT)** for ALL reflexive $A$ | **YES** | **YES** | **YES (ALL $q \ge 2$)** | NO | **YES** (intra-fiber $\in E_{\mathrm{sym}}$) |
| **`T_m`** (`liftZeroZ`) | **YES (EXACT)** for ALL reflexive $A$ (even $F \neq \emptyset$ & digons!) | **YES** | **YES** | Only if `Oriented` (digon creates $C_3$!) | **YES** | **NO** (sets $z' = 0$ on intra-fiber $E_{\mathrm{asym}}$!) |
| **`T_m`** (`liftOneZ`) | **NO!** Exact shift: **`row(i, r) = base(i) + (m_i - 1 - r)`** | **YES** (equality at fiber sink $r = m_i - 1$) | **YES** | Only if `Oriented` | **YES** | **YES** (still gives `unw => weighted`!) |
| **`K_m`** (`liftZeroZ`) | **YES (EXACT)** for ALL reflexive $A$ | **YES** | **NO** (creates digons) | **NO** (creates 2-cycles) | **NO** | **YES** (preserves $F = \emptyset$!) |

**Proof of all non-obvious entries:**
1. **`I_m` (Master Blowup for BOTH `Oriented` and `A_asym`-Dominated):**
   - Exact row identity holds for **ALL** reflexive $A$ (already proved without digon-freeness in `AdaptiveBNoGoAndUncrossing.univCFZRow_blowup_eq`!): for intra-fiber $x = (i, r) \neq y = (i, s)$, $\Gamma^{A[I_m]}_{x, y} = \{(x, y)\}$ (no inter-fiber $q = (j, t)$ can satisfy both $\neg A(j, i)$ and $A(j, i)$), so $z'(x, y) - z'(x, y) = 0$ identically; for inter-fiber $i \neq k$, $\mathrm{proj}(\Gamma^{A[I_m]}_{(i,r),(k,s)}) = \Gamma^A_{i, k}$.
   - Preservation: (a) `IsOriented` is preserved since intra-fiber has no arcs; (b) `E_asym(A[I_m])` consists exclusively of inter-fiber pairs $((i, r), (j, s))$ with $(i, j) \in E_{\mathrm{asym}}(A)$ (intra-fiber distinct pairs are in $E_{\mathrm{sym}}$!), so `liftZeroZ z` (and `liftZ z`) satisfies `IsAsymDomZ` on $A[I_m]$ whenever $z$ does on $A$; (c) any strict cycle in $A[I_m]$ changes fibers at every step, preserving `Girth > q` for all $q \ge 2$!
   - $\mathbb{Q}_{>0}$-density + `univCFZRow_lipschitz_weight` (whose proof fixes $z$ and varies only $w$, so `IsAsymDomZ` is untouched!) immediately yields **exact unweighted $\iff$ real-weighted equivalence** for ALL four classes: General Reflexive, **Oriented**, **`A_asym`-Dominated**, and **Girth $> q$**!
2. **`T_m` Exact General Identity & Exact `A_asym`-Dominated / Non-Edge / Digon Obstructions:**
   - For ANY reflexive $A$ (even with $F \neq \emptyset$ and digons!), for intra-fiber $s < r$ in $T_{m_i}$, $\Gamma^{A[T_m]}_{(i, r), (i, s)} = \emptyset$ (any inter-fiber $p = (j, t)$ would need $A(i, j) \land \neg A(i, j)$; any intra-fiber $t \ge r > s$ violates $\neg A'((i,s),(i,t))$). And for $i \neq k, \neg A(i, k)$, $\mathrm{proj}(\Gamma^{A[T_m]}_{(i, r), (k, s)}) = \Gamma^A_{i, k}$.
   - Hence with `liftZeroZ`: exact row equality holds for ALL reflexive $A$.
   - **Exact Obstruction 1 (`A_asym`-Dominated):** Intra-fiber arcs $(i, r) \to (i, s)$ ($r < s$) lie in $E_{\mathrm{asym}}(A[T_m])$, so `A_asym`-Dominated FORCES `liftOneZ`, which adds $+1$ for each $s \in \{r+1, \dots, m_i - 1\}$ with $0$ negative contribution from $s < r$, giving the exact shift identity
     $$\operatorname{univCFZRow}(A[T_m], \mathbf{1}, \mathrm{liftOneZ}(z), (i, r)) = \operatorname{univCFZRow}(A, m, z, i) + (m_i - 1 - r).$$
     This breaks exact row equality and breaks `SNC_2` / `CH(q)` when $F \neq \emptyset$ (explicit witness: $C_4[T_{[2,1,1,1]}]$ gives $+1 \neq 0$ at $(0, 0)$, whereas $C_4[I_{[2,1,1,1]}]$ matches $0$ identically!). Remarkably, because $m_i - 1 - r \ge 0$ with equality at $r = m_i - 1$, `min_row == min_base` STILL holds!
   - **Exact Obstruction 2 (Digons + `T_m` creates $C_3$):** On the 2-vertex digon $K_2$ with $m = [2, 1]$, $K_2[T_m]$ contains the directed 3-cycle $(0, 0) \to (0, 1) \to (1, 0) \to (0, 0)$.
3. **`K_m` (Secondary Blowup for `A_asym`-Dominated & Semi-Complete):** Intra-fiber pairs are digons (neither in $E_{\mathrm{compat}}$ nor in $N_{\mathrm{non}}$), and inter-fiber $\Gamma$ projects identically onto $\Gamma^A_{i, k}$, giving exact row identity and exact unweighted $\iff$ real-weighted equivalence for `A_asym`-Dominated and Semi-Complete ($F = \emptyset$) digraphs. $\square$

---

## 7. Lean 4.35 Formalization Blueprint (`OrientedAndAsymUnivCFZ.lean` & `TournamentUnivCFZ.lean`)

Zero external axioms, pure Mathlib (`Finset`, `Fintype`, `Mathlib.Combinatorics.Hall.Finite`, `linarith`, `omega`), re-using `ReflRel`, `univCFZRow`, `UniversalCoupledCFZ`, `HallFlowCert`, `IsTournament`, and `univCFZRow_lipschitz_weight` from `UniversalCoupledCFZ.lean` and `blowupRel`, `liftZ`, `univCFZRow_blowup_eq` from `AdaptiveBNoGoAndUncrossing.lean`:

### Module A: `OrientedAndAsymUnivCFZ.lean` (~280 LoC)
1. **Definitions (`~35 LoC`):**
   - `IsOriented (A : ReflRel V) : Prop := ∀ u v, u ≠ v → A.rel u v → ¬ A.rel v u`
   - `IsAsymDomZ (A : ReflRel V) (z : V × V → ℝ) : Prop := ∀ u v, A.rel u v → ¬ A.rel v u → z (u, v) = 1`
   - `AsymDomUnivCFZ (A : ReflRel V) (w : V → ℝ) : Prop := ∀ z, (∀ e, 0 ≤ z e ∧ z e ≤ 1) → IsAsymDomZ A z → ∃ i, univCFZRow A.rel w z i ≤ 0`
   - `indepBlowupRel`, `cliqueBlowupRel`, `liftZeroZ`, `liftOneZ`.
2. **Independent-Set Preservation & Master Equivalence (`~120 LoC`):**
   - `indepBlowupRel_isOriented : IsOriented A → IsOriented (indepBlowupRel A m)` (5 lines)
   - `indepBlowupRel_asymArc_iff : (A' x y ∧ ¬ A' y x) ↔ x.1 ≠ y.1 ∧ A x.1 y.1 ∧ ¬ A y.1 x.1` (8 lines)
   - `liftZeroZ_isAsymDomZ : IsAsymDomZ A z → IsAsymDomZ (indepBlowupRel A m) (liftZeroZ z)` (5 lines)
   - `indepBlowupRel_girthGtQ : IsCompat A A^{q-1} → IsCompat A' (A')^{q-1}` (20 lines)
   - `unweighted_oriented_iff_realWeighted` & `unweighted_asymDom_iff_realWeighted` (direct port of `unweighted_tournaments_iff_realWeighted`, ~45 lines each, zero new ideas needed!).
3. **General `transBlowupRel` Identity & `liftOneZ` Shift Obstruction (`~125 LoC`):**
   - `transBlowupRel_univCFZRow_eq_general` (drops `IsTournament T` from `tournament_transitive_blowup_univCFZ_eq`!)
   - `transBlowupRel_liftOneZ_shift_eq : univCFZRow (transBlowupRel A m).rel 1 (liftOneZ z) x = univCFZRow A.rel (fun i => (m i : ℝ)) z x.1 + (m x.1 - 1 - x.2.val : ℝ)`
   - `cliqueBlowupRel_univCFZRow_eq` & `unweighted_semiComplete_asymDom_iff_realWeighted`.

### Module B: `TournamentUnivCFZ.lean` (~360 LoC)
1. **Theorem 2 — Sink-Arc Cycle & Locally Out-Sink Closure (`~90 LoC`):**
   - `IsSinkArc T u v : Prop := u ≠ v ∧ T.rel u v ∧ ∀ x, x ≠ u → x ≠ v → T.rel u x → ¬ T.rel v x`
   - `sinkArcCycle_hallFlowCert` (`L`-cycle $v : \mathrm{Fin}\ L \to V$ injective with `IsSinkArc T (v r) (v (r + 1))` $\implies$ `HallFlowCert T w p` with $p = \frac{1}{L}\mathbf{1}_C$)
   - `locallyOutSink_universalCoupledCFZ` (pigeonhole cycle extraction via `Fintype.exists_ne_map_eq_of_card_lt` on iterates of the out-sink selector!).
2. **Theorem 1 — Unweighted $\delta^+(T) \le 4$ & All $n \le 10$ Closure (`~180 LoC`):**
   - `minOutDeg_arcCount_lowerBound` (Lemma 1.1: `2 * |Y| ≥ |X| + 1` via double counting `Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow`!)
   - `unweighted_tourn_delta_le_4_exists_t1_matching` (exact Failure-Mode-1 & Failure-Mode-2 case split + `Finset.all_card_le_biUnion_card_iff_exists_injective`!)
   - `unweighted_tourn_card_le_10_universalCoupledCFZ` (from `∑ v, d^+(v) = n*(n-1)/2 ⇒ ∃ v, d^+(v) ≤ 4` for `n ≤ 10`!).
3. **Theorem 3 — $T$-Transitively-Closed $m = 1$ & `WeightedBCCT` Bridge (`~50 LoC`):**
   - `tourn_transClosed_cfzRow_le_zero` (4-line invocation of `WeightedBCCT.exists_real_weighted_snc_nonneg`!).
4. **Theorem 4 — `F_good/F_bad` Girth-$\ge 5$ & Regular Product-Block Super-Expansion (`~40 LoC`):**
   - `fBad_no_c3`, `fBad_no_c4`, `fBad_nbhd_disjoint_fGoodT`, `regular_product_block_super_expansion`.
