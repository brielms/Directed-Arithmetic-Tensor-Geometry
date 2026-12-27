# Helium B1 — `SNC(q)` / `CH(3)` via Polymatroid–Shearer Fractional Covers & Repaired Left-Galois Residuals

**Wave:** B (Anti-Zeno Open-Conjecture Discovery)  
**Target Directory:** `studies/targets/ch/helium_b1_sncq_shearer_cover/`  
**Exact-Rational Verification Script:** [`verify_b1.py`](file:///C:/Users/briel/code/datg/studies/targets/ch/helium_b1_sncq_shearer_cover/verify_b1.py) (`10866` AST nodes, `0` floats, `0` raw `/`, stdlib-only, `EXIT=0`, `0` warnings, `0` `__pycache__`)  
**Baselines Read:** [`neon33_allq_v2_core_strike/report.md`](file:///C:/Users/briel/code/datg/studies/targets/ch/neon33_allq_v2_core_strike/report.md), [`neon21_galois_residual_lift/report.md`](file:///C:/Users/briel/code/datg/studies/targets/snc/neon21_galois_residual_lift/report.md), [`DATG/Targets/CH/V2Strike.lean`](file:///C:/Users/briel/code/datg/DATG/Targets/CH/V2Strike.lean), [`DATG/Core/GaloisResidual.lean`](file:///C:/Users/briel/code/datg/DATG/Core/GaloisResidual.lean), [`DATG/Core/EntropicLLL.lean`](file:///C:/Users/briel/code/datg/DATG/Core/EntropicLLL.lean), [`DATG/Core/MatroidIntersection.lean`](file:///C:/Users/briel/code/datg/DATG/Core/MatroidIntersection.lean).

---

## 1. Executive Summary (Brutally Honest Verdict)

Rather than chasing decimals inside known walls, this strike tested both halves of the `SNC(q)` / `CH(3)` roadmap for binary exact closures or exact impossibility theorems. Every claim below distinguishes **proved theorem**, **exact computational verification**, and **impossibility barrier**:

| # | Result | Status | Headline Exact Statement | Lean Formalizability |
|---|---|---|---|---|
| **1** | **Universal Vacuity & Dominance of `ch_polymatroid_shearer_sncQ_obstruction`** | **Proved Theorem** + 144 exact checks | **No** fractional $k$-cover $(\mathcal{F}, \alpha)$ by nonempty proper sets (local or unrestricted, on any graph family) can **ever** contradict `ch_polymatroid_shearer_sncQ_obstruction` or even the unweakened `reachBallPolymatroid` Shearer bound; the slack is identically $\sum_v (c_v - k) w(v) + q \sum_S \alpha_S b_w(S) \ge q \sum_S \alpha_S > 0$. Same dominance holds on every proper $T \subsetneq V$. | **Trivial (5–15 lines)** |
| **2** | **True Non-Vacuous Farkas Dual of `allQ_weighted_shell_contraction` + Exact Diameter Closure** | **Proved Equivalence & Closure** + exact simplex LP | Weighted `hcontract` fails iff $\exists \alpha \ge 0, \alpha \ne 0$ with $\sum_S \alpha_S (\mathbf{1}_{y \in S^{+q} \setminus S^+} - (q-1)\mathbf{1}_{y \in S^+ \setminus S}) \ge 0$ for all $y$. Uniform singleton $\alpha_v = 1/n$ closes **full weighted `SNC(q)`** whenever $\mathrm{diam}(G) \le q$ and $q \Delta^-(G) + 1 \le n$. Structured ball covers $\{v\}^+, \{v\}^-, N^+(v), N^-(v)$ all fail on `C_7(1,2)` and `C_10(1,2,3)`. `111` random dense/SC `QFree(3)` digraphs give `0` weighted `SNC(3)` failures. | **Easy (20–40 lines)** |
| **3** | **All-$q$ Weighted `1`-Fragment Spanning Theorem** (upgrades `V2Strike.lean:284`) | **Proved Theorem** + tight witnesses | On every minimal weighted `SNC(q)` counterexample ($q \ge 2$), **every** weighted $1$-fragment $F$ satisfies **$F^{+q} = V$**, $w(V) < w(F) + q\kappa_{1,w}(G)$, and **$w(V \setminus F^+) < (q - 1)\kappa_{1,w}(G)$** (tight on `C_4, C_5, C_6, C_7(1,2)`). Gives the clean Hamidoune $\kappa_1$-dichotomy pinning any minimal `CH(q)` counterexample ($\delta^+, \delta^- \ge d, n \le q d$) strictly to $\frac{qd + 2}{2q - 1} \le \kappa_1 \le d - 1$ (empty for $q = 3, d \le 3$). | **Easy (25–45 lines)** |
| **4** | **Sharp Unweighted `SNC(3)` Out-Degree Threshold: $\delta^+(G) \le 3$ vs. $\delta^+(G) = 4$** | **Proved** ($\delta^+ \le 2$; $\delta^+ \le 1$ all $q$); **Proved + exhaustive finite check** ($\delta^+ = 3$); **Explicit 25-vertex witness** ($\delta^+ = 4$) | Every finite nonempty `QFree(3)` digraph with $\delta^+(G) \le 3$ (arbitrary $n$) satisfies unweighted `SNC(3)` at **every** minimum-out-degree vertex $v$. At $\delta^+(G) = 4$, an explicit **25-vertex strongly connected `QFree(3)` digraph** has $\delta^+ = d^+(0) = 4$ yet $|N^{++}(0)| + |N^{+++}(0)| = 7 < 8$ via an $N^2 \to N^1$ back-arc `(8, 1)`. | **Easy** ($\delta^+ \le 2$: ~40 lines; $\delta^+ \le 1$ all $q$: ~15 lines; $\delta^+ = 3$: ~100 lines + `CH(3)` at $d=3, n=9$) |
| **5** | **Exact All-$q$ Residual-to-$H$ Injection** (generalizing `Φ_w(R) ≤ Φ_w(H)`) | **Proved Theorem** + 300 weighted checks (`q = 3, 4`) | For every $q \ge 2$, every `QFree(q)` $G$, every maximal $H \in \mathrm{Ext}_q(G)$, and every $w : V \to \mathbb{R}_{\ge 0}$, $\Phi_w(G \setminus H) \le \Phi_w(H) + \sum_{\substack{b \to_H a,\, \mathrm{dist}_H(a,b)=q \\ \exists u:\, u \to_G b,\, \{a,u\} \text{ missing}}} w(a)w(b) \le \sum_v w(v) w(B_q^{+,H}(v) \setminus B_1^{+,H}(v))$. Explains in 1 line why $B_R \cap (B_H \cup B_H^{\mathrm{op}}) = \emptyset$ at $q = 3$. | **Easy (50–80 lines)** |
| **6** | **Exact Telescoping `SNC(q)` Potential $\Psi_w^{(q)}$ & Unbounded-Ratio Impossibility Walls** | **Proved Theorems** + exact polynomial & finite witnesses | The unique submodular telescoping potential $\Psi_w^{(q)}(H) = \frac{1}{q-1}\sum_v w(v)\sum_{j=1}^{q-1} w(H_v^{+j} \setminus H_v)$ obeys $\Psi_w^{(q)}(R^+) - \Psi_w^{(q)}(R) = \frac{1}{q-1}\sum_v w(v)(w(R_v^{+q}\setminus R_v^+) - (q-1)w(R_v^+\setminus R_v))$. However, on the **fixed 6-vertex SC fixed point** $H_6 = (G_6 \setminus H_6)^+$ with $w_M = (M, M, 1, M, 1, 1)$ ($M \ge 1$), $\Phi_{w_M}(R_6) = 2M^2 + 5M + 2$ vs. $\Phi_{w_M}(H_6) = 8M$ and $\Phi_{2, w_M}(R_6) = 8M$ vs. $\Phi_{2, w_M}(H_6) = 2M^2 + 5M + 2$ — **simultaneously killing** $\Phi_w + \lambda \Phi_{2,w}$ for **all** $\lambda \in [0, 1)$, $\Phi_w + C w_{\mathrm{miss}}$ for **all** $C$, symmetric `op`, quadratic $b_w^2$, multiplicative $\prod$, and unweighted-in-$v$ sums with **unbounded $\Omega(M)$ or $1/\lambda$ gap**. Explicit finite witnesses also kill $\Phi_{12}$ (`n=5` non-SC `4>3`, `n=8` SC `20>19`), unweighted $b_1(R) \le b_1(H) + \mathrm{anti}(H)$ (`n=10`, `23 > 13 + 9`), and ratio potentials (`n=7` SC, `23/28 < 1`). | **Easy (30–60 lines for `G_6, H_6` `w_M` identities)** |

**Bottom line on open `SNC(3)` / `CH(3)`:** Neither `ch_polymatroid_shearer_sncQ_obstruction` nor any natural 1-step/2-step/symmetric/penalty/ratio variant of the Left-Galois residual potential $\Phi_w(H)$ survives to prove unrestricted `SNC(3)` (let alone `CH(3)`). The positive exact closures discovered here are (i) the all-$q$ weighted $1$-fragment spanning theorem $F^{+q} = V$, (ii) the uniform singleton dual closure ($\mathrm{diam} \le q, q\Delta^- + 1 \le n$), (iii) the exact unweighted `SNC(3)` threshold $\delta^+(G) \le 3$ (and $\delta^+ \le 1$ for all $q$), and (iv) the exact all-$q$ Residual-to-$H$ injection characterizing the exact $C_{q+1}$-closing defect term.

---

## 2. Part 1 — Exact Vacuity of `ch_polymatroid_shearer_sncQ_obstruction` & Non-Vacuous Pivot

In [`DATG/Targets/CH/V2Strike.lean`](file:///C:/Users/briel/code/datg/DATG/Targets/CH/V2Strike.lean#L329-L399), `ch_polymatroid_shearer_sncQ_obstruction` sets $S^+ = \mathrm{closedOut}(G, S) = S \cup N_G^+(S)$ and assumes `hcontract`:
$$\forall \emptyset \ne X \subsetneq V:\qquad w(X^{+q} \setminus X^+) < (q - 1)\, b_w(X), \qquad b_w(X) := w(X^+ \setminus X).$$
It then applies `EntropicLLL.shearer_intPolymatroid_ineq` to `reachBallPolymatroid G q w` ($f(S) = w(S^{+q})$) to deduce that for every fractional $k$-cover $(\mathcal{F}, \alpha)$ of $V$ by nonempty proper sets ($\alpha_S \ge 0$, $\exists S_0 \in \mathcal{F}$ with $\alpha_{S_0} > 0$, $\forall v \in V,\; c_v := \sum_{S \in \mathcal{F}: v \in S} \alpha_S \ge k$):
$$k\, w(V) + (q - 1)\sum_{S \in \mathcal{F}} \alpha_S w(S) < q \sum_{S \in \mathcal{F}} \alpha_S w(S^+). \tag{1}$$

### Theorem 1 (Universal Vacuity & Dominance — Proved, 0 Exceptions Possible)

Let $G$ be **any** finite digraph on $n = |V|$ vertices, $q \ge 2$, $w : V \to \mathbb{N}$ satisfying `hcontract` (indeed, `0 ≤ w(S^{+q} \ S^+) < (q-1) b_w(S)` alone implies **$b_w(S) \ge 1$ for every nonempty proper $S \subsetneq V$**, without using `QFree(q)`, `reachBall`, or any degree assumption!). Then for **every** fractional $k$-cover $(\mathcal{F}, \alpha)$ of $V$ by nonempty proper sets ($\alpha_S \ge 0$, $\alpha_{S_0} > 0$, $c_v \ge k$):

1. **Exact algebraic identity:** Using $w(S^+) = w(S) + b_w(S)$ and $\sum_S \alpha_S w(S) = \sum_v c_v w(v)$,
   $$q \sum_{S \in \mathcal{F}} \alpha_S w(S^+) - (q - 1)\sum_{S \in \mathcal{F}} \alpha_S w(S) - k\, w(V) = \underbrace{\sum_{v \in V} (c_v - k)\, w(v)}_{\ge 0} + \underbrace{q \sum_{S \in \mathcal{F}} \alpha_S\, b_w(S)}_{\ge q \sum \alpha_S > 0} \ge q \sum_{S \in \mathcal{F}} \alpha_S > 0.$$
   For $k \ge 0$, the explicit dual vector $y_v := w(v) + \frac{q}{n - 1}$ satisfies $y(S) = w(S) + \frac{q|S|}{n-1} \le w(S) + q \le w(S) + q b_w(S)$ for every proper nonempty $S$, certifying the additional margin $\ge \frac{k q n}{n - 1}$.
2. **Unweakened Shearer vacuity:** Since $S \subseteq S^{+q}$, the unweakened `reachBallPolymatroid` Shearer inequality itself satisfies $\sum_S \alpha_S w(S^{+q}) \ge \sum_S \alpha_S w(S) = \sum_v c_v w(v) \ge k w(V)$ identically for **every** digraph and cover.
3. **Proper-subset dominance:** Even restricting $(\mathcal{F}, \alpha)$ to nonempty proper subsets $S \subseteq T$ covering an arbitrary proper subset $T \subsetneq V$ ($k \ge 0$), every $y \in \partial^+ T$ has an in-neighbor $u_y \in T$ covered $\ge k$ times and satisfies $y \notin T \supseteq S$, so $\sum_{S \in \mathcal{F}} \alpha_S b_w(S) \ge k\, b_w(T)$. Hence `hcontract(T)` alone strictly implies
   $$k\, w(T^{+q}) < k\, w(T) + k q\, b_w(T) \le \sum_{S \in \mathcal{F}} \alpha_S \big(q w(S^+) - (q - 1) w(S)\big).$$

*Consequence:* **No** fractional $k$-cover — neither out-balls, in-balls, 2-balls, Hamidoune atoms, cycle-shell covers, nor unrestricted hypergraph covers — can ever refute `hcontract` via `ch_polymatroid_shearer_sncQ_obstruction` (even when paired with an upper bound on $w(S^+)$, since $w(S^+) \ge w(S)$ already guarantees $\text{RHS} - \text{LHS} \ge 0$). Note that covering by closed out-neighborhoods $S^+$ (applying `reachBallPolymatroid G (q-1) w`) also collapses identically because $S \subseteq S^+ \implies c_v \le c_v^+$, giving $q(c_v^+ - k) - (q-1)(c_v - k) = (c_v^+ - k) + (q-1)(c_v^+ - c_v) \ge 0$.

### 2.2 The True Non-Vacuous Pivot: Exact Farkas Dual of `hcontract`

Write `hcontract` as $M w < 0$ where $M_{S, y} := \mathbf{1}_{y \in S^{+q} \setminus S^+} - (q - 1)\mathbf{1}_{y \in S^+ \setminus S}$. By Farkas' Lemma, there is no $w \in \mathbb{R}_{\ge 0}^V$ satisfying `hcontract` if and only if there exists $\alpha \ge 0, \alpha \ne 0$ with $M^T \alpha \ge 0$, i.e.:
$$\forall y \in V:\qquad \sum_{S} \alpha_S\, \mathbf{1}_{y \in S^{+q} \setminus S^+} \ge (q - 1)\sum_{S} \alpha_S\, \mathbf{1}_{y \in S^+ \setminus S}. \tag{2}$$

* **Exact Uniform Singleton Closure (Proved):** On singletons $S = \{v\}$, (2) is precisely weighted `SNC(q)` on $G^{\mathrm{op}}$. Whenever $G$ is `QFree(q)` with $\mathrm{diam}(G) \le q$ and $q\,\Delta^-(G) + 1 \le |V|$, the uniform singleton vector $\alpha_v = 1/|V|$ satisfies $\sum_v \alpha_v M_{\{v\}, y} = \frac{1}{|V|}(|V| - 1 - q d^-(y)) \ge 0$ for every $y$, **closing full weighted `SNC(q)` for all $w : V \to \mathbb{N}$** (verified on `C_4`, `C_5` at $q=4$, `C_7(1,2)`, `C_10(1,2,3)`).
* **Exact-Rational Simplex Results (`verify_b1.py` Block 2, Bland's rule):**
  * Closed out-/in-balls $\{v\}^+, \{v\}^-$ **fail** (2) on `C_4`, `G_6`, `G_7`, `C_7(1,2)`, `C_4[TT_2]`, `C_10(1,2,3)`.
  * Open out-/in-neighborhoods $N^+(v), N^-(v)$ **fail** (2) on `C_7(1,2)` and `C_10(1,2,3)`.
  * Singletons $\{v\}$ **succeed** on all 8 named benchmarks and on **111 / 111** random dense maximal and strongly connected `QFree(3)` digraphs on $n \in \{6, \dots, 10\}$ (i.e., **0** weighted `SNC(3)` counterexamples found).

---

## 3. Part 2 — Exact Positive Closures: Weighted `1`-Fragment Spanning & `SNC(3)` Degree Threshold

### Theorem 2 (All-$q$ Weighted `1`-Fragment Spanning Theorem — Proved, Upgrades `V2Strike.lean:284`)

Let $q \ge 2$ and let $(G, w)$ satisfy `allQ_weighted_shell_contraction` (`hcontract`). Define $\kappa_{1,w}(G) := \min \{b_w(X) : X \ne \emptyset,\; X^+ \ne V\}$ (matching `DATG.Core.AdditiveStructure.weightedKappa G w 1`), and let $F$ be **any** weighted $1$-fragment ($F \ne \emptyset$, $F^+ \ne V$, $b_w(F) = \kappa_{1,w}(G)$). Then:
$$F^{+q} = V, \qquad w(V) < w(F) + q\,\kappa_{1,w}(G), \qquad \text{and} \qquad w(V \setminus F^+) < (q - 1)\,\kappa_{1,w}(G).$$

*Proof (4 lines):* Rewrite `hcontract(F)` as the telescoping sum $\sum_{t=1}^{q-1} b_w(F^{+t}) < (q - 1) b_w(F)$. If $F^{+q} \ne V$, then for every $t \in \{1, \dots, q-1\}$, $F^{+t}$ is nonempty and $(F^{+t})^+ = F^{+(t+1)} \subseteq F^{+q} \subsetneq V$, so $F^{+t}$ is $1$-separable and $b_w(F^{+t}) \ge \kappa_{1,w}(G) = b_w(F)$; summing contradicts `hcontract(F)`. Hence $F^{+q} = V$. Plugging $w(F^{+q}) = w(V)$ into `ch_minimal_sncQ_weighted_fragment_obstruction` gives $w(V) < w(F) + q\kappa_{1,w}(G)$, and subtracting $w(F^+) = w(F) + \kappa_{1,w}(G)$ yields $w(V \setminus F^+) < (q - 1)\kappa_{1,w}(G)$. $\square$

* **Exact tightness (`verify_b1.py` Block 3):** Equality $|V \setminus F^+| = (q - 1)\kappa_1(G)$ with $F^{+q} = V$ is achieved on `C_4` ($q=3, \kappa_1=1$), `C_5` ($q=3, \kappa_1=1$), `C_6` ($q=4, \kappa_1=1$), and `C_7(1,2)` ($q=3, \kappa_1=2, |V \setminus F^+| = 4$).
* **Hamidoune $\kappa_1$-dichotomy corollary:** On any minimum-order `CH(q)` counterexample with $\delta^+(G), \delta^-(G) \ge d$ and $|V| \le q d$, combining `ch_weighted_kappa_shell_expansion` ($1 + 2d + (q-2)\kappa_1 \le qd \Rightarrow \kappa_1 \le d - 1$ for $q \ge 3$) with induction on $G[V \setminus F^+]$ ($|V \setminus F^+| \ge q(d - \kappa_1) + 1$) and $|V \setminus F^+| \le (q-1)\kappa_1 - 1$ pins $\kappa_1$ strictly to $\frac{qd + 2}{2q - 1} \le \kappa_1 \le d - 1$ (empty for $q = 3, d \le 3$; first active at $d = 4, \kappa_1 = 3$).

### Theorem 3 (Sharp Unweighted `SNC(3)` Minimum-Out-Degree Threshold)

1. **All $q \ge 2$, $\delta^+(G) \le 1$ (Proved, 3 lines):** If $\delta^+(G) = 0$, trivial. If $d^+(v) = 1$, extend $v = u_0 \to u_1 \to \dots \to u_q$ using $\delta^+(G) \ge 1$; by `QFree(q)` all $q + 1$ vertices are distinct, so $|B_q^+(v) \setminus B_1^+(v)| \ge q - 1 = (q - 1) d^+(v)$.
2. **$q = 3$, $\delta^+(G) = 2$ (Proved unconditionally via `ch_q3_two_fifths`):** Pick $v$ with $d^+(v) = 2$ and let $N^1, N^2, N^3$ be the distance shells. If $N^3 = \emptyset$, then $B_2^+(v) = \{v\} \cup N^1 \cup N^2$ is out-closed with $\delta^+ \ge 2$, so `ch_q3_two_fifths` ($5\cdot 2 + 3 = 13 \le 2|B_2^+(v)|$) forces $|B_2^+(v)| \ge 7$, i.e., $|N^2| \ge 4 = 2d^+(v)$. Otherwise $|N^3| \ge 1$. Since $G[N^1]$ is acyclic (size $2$), a sink gives $|N^2| \ge 2$. If $|N^2| + |N^3| \le 3$, then $|N^2| = 2, |N^3| = 1$. Any back-arc $w \to u$ ($w \in N^2, u \in N^1$) is impossible: if $u$ has an arc to the other vertex $u' \in N^1$, then $u'$ (cannot return to $u$) sends to both vertices of $N^2$, creating the $3$-cycle $u \to u' \to w \to u$; else $u$ sends to both vertices of $N^2$, creating the $2$-cycle $u \to w \to u$. Thus $N^2$ sends all arcs into $N^2 \cup N^3$ (size $3$), forcing a $2$-cycle inside $N^2$, contradiction. $\square$
3. **$q = 3$, $\delta^+(G) = 3$ (Exhaustively verified local check + `CH(3)` at $d = 3, n = 9$):** Pick $v$ with $d^+(v) = 3$. A sink of $G[N^1]$ gives $|N^2| \ge 3$. Suppose $m_2 + s \le 5$.
   * $(m_2, s) = (5, 0)$: $B_2^+(v)$ is an out-closed $9$-vertex `QFree(3)` digraph with $\delta^+ \ge 3$, impossible by `CH(3)` at $d = 3$ ($n \ge 10$, Caccetta–Häggkvist 1978).
   * $(m_2, s) \in \{(3, 2), (4, 1)\}$ (and hence their strict tightenings $(3, 0), (3, 1), (4, 0)$): `verify_b1.py` Block 4 exhaustively checks **all** 6 non-isomorphic acyclic $G[N^1]$, **all** $N^1 \to N^2$ fillings to out-degree $3$, **all** legal $N^2 \to N^1$ back-arcs, and **all** `QFree(3)` orientations on $N^2$ (even without requiring reachability of every $w \in N^2$), finding **`feasible = False`** in both cases.
   *(Note: $\delta^+ \le 3$ closes unweighted `SNC(3)` for **arbitrary** $n$, strictly stronger than `CH(3)` at $d \le 3$.)*
4. **Sharp Barrier at $\delta^+(G) = 4$ (Explicit 25-vertex SC `QFree(3)` Witness):** `verify_b1.py` Block 4 constructs a strongly connected `QFree(3)` digraph $G_{25}$ on 25 vertices (attaching `I(13,4)` = $C_{13}(1,2,3,4)$ to a 12-vertex local shell configuration with back-arc `8 → 1` from $N^2(0) = \{5,6,7,8\}$ to $N^1(0) = \{1,2,3,4\}$, plus `(12, 0)`) satisfying $\delta^+(G_{25}) = d^+(0) = 4$ yet $|N^{++}(0)| + |N^{+++}(0)| = 4 + 3 = 7 < 8 = 2 d^+(0)$. Thus the single-vertex minimum-out-degree argument breaks sharply between $d = 3$ and $d = 4$.

---

## 4. Part 3 — Exact All-$q$ Residual-to-$H$ Injection & Impossibility Walls for Repaired $q = 3$ Left-Galois Potentials

### Theorem 4 (All-$q$ Exact Residual-to-$H$ Injection — Proved, Generalizes `Φ_w(R) ≤ Φ_w(H)`)

Let $q \ge 2$, let $G$ be any finite `QFree(q)` digraph, let $H \in \mathrm{Ext}_q(G)$ be **maximal**, let $R = G \setminus H$, and let $w : V \to \mathbb{R}_{\ge 0}$. Then:
$$\Phi_w(R) \le \Phi_w(H) + \sum_{\substack{a, b \in V:\, b \to_H a,\, \mathrm{dist}_H(a, b) = q \\ \exists u:\, u \to_G b,\, \{a, u\} \text{ missing in } H}} w(a)\, w(b) \le \sum_{v \in V} w(v)\, w\big(B_q^{+, H}(v) \setminus B_1^{+, H}(v)\big).$$

*Proof (6 lines):* Take $(v, y) \in B_R$ ($y \in \partial^+_G R_v$).
* **Case 1 ($y \notin H_v$):** Since $R_v \subseteq H_v$, we have $(v, y) \in B_1^{(G)}(H)$, so $y \in \partial^+_G H_v \subseteq N_H^{++}(v)$ (and $\neg(y \to_H v)$, since $v \to_H^{\le 2} y$ and $H$ is `QFree(q)` for $q \ge 3$).
* **Case 2 ($y \in H_v$, so $v \to_H y$):** Since $y \notin R_v = \bigcap_{u \in N_G^-[v]} H_u$, pick $u \in N_G^-(v)$ with $y \notin H_u$. If $y \to_H u$, then $v \to_H y \to_H u \to_G v$ is a directed $3$-cycle in $H$ (impossible for $q \ge 3$; at $q = 2$ this is the classic `B_1^{(G)}(H)` injection). Hence $\{u, y\}$ is **missing** in $H$. By maximality of $H$ in $\mathrm{Ext}_q(G)$, adding $u \to y$ creates a cycle of length $\le q$ in $H$, yielding a directed $H$-path $y \to_H^\ell u$ with $2 \le \ell \le q - 1$. Appending $u \to_G v$ gives a path $y \to_H^{\ell+1} v$ of length $\le q$; since $v \to_H y$ and $H$ is `QFree(q)`, this forces $\mathrm{dist}_H(y, v) = q$. Map $(v, y) \mapsto (y, v)$. Cases 1 and 2 are disjoint (Case 1 has $\neg(b \to_H a)$, Case 2 has $b \to_H a$) and both land in $\{(a, b) : 2 \le \mathrm{dist}_H(a, b) \le q\}$. $\square$

*Note:* This explains in **one sentence** why Neon #21 observed $B_R \cap (B_H \cup B_H^{\mathrm{op}}) = \emptyset$ on `G_6, H_6`: Subcase 2a ($y \to_H u$) is unconditionally forbidden by `QFree(3)`, forcing **every** Case 2 pair into the $C_4$-closing defect set $\{b \in N_H^-(a) : \mathrm{dist}_H(a, b) = 3\}$. Verified with `0` failures across `150` maximal `Ext_3` (3 exact equalities) and `150` maximal `Ext_4` (2 exact equalities) with arbitrary weights including `0`.

### 4.1 Exact Telescoping Potential $\Psi_w^{(q)}$

Notice that the exact `SNC(q)` target condition on $R_v = (G \setminus H)_v$ is obtained by telescoping the **submodular** potential
$$\Psi_w^{(q)}(H) := \frac{1}{q - 1} \sum_{v \in V} w(v) \sum_{j=1}^{q-1} w(H_v^{+j} \setminus H_v) = \sum_{v \in V} w(v) \sum_{j=0}^{q-2} \frac{q - 1 - j}{q - 1}\, b_w(H_v^{+j}),$$
which satisfies the exact identity
$$\Psi_w^{(q)}(R^+) - \Psi_w^{(q)}(R) = \frac{1}{q - 1} \sum_{v \in V} w(v)\,\Big(w(R_v^{+q} \setminus R_v^+) - (q - 1)\, w(R_v^+ \setminus R_v)\Big).$$
At $q = 3$, $2\Psi_w^{(3)}(H) = 2\Phi_w(H) + \Phi_{2, w}(H)$ (i.e., $\lambda = \tfrac{1}{2}$ in the 1-parameter family $P_{\lambda, w}(H) := \Phi_w(H) + \lambda \Phi_{2, w}(H)$, interpolating between $\Phi_w$ at $\lambda = 0$ and $\Phi_{12, w}$ at $\lambda = 1$).

### Theorem 5 (Exact Fixed-Point & Unbounded-Ratio Impossibility Walls at $q = 3$)

On Neon #21's strongly connected 6-vertex witness `G_6, H_6` (`8` and `11` arcs; `missing(H_6) = anti(H_6) = {(0,5), (1,2), (1,4), (3,5)}`):

1. **$H_6$ is an exact fixed point of the Left-Galois residual endomorphism:** $H_6 = (G_6 \setminus H_6)^+$, so $R_6^+ = H_6$ identically. (Thus **no** `Ext_3(G)`-only penalty term $F(H)$ can repair $\Psi(R^+) \ge \Psi(R)$ at $H_6$.)
2. **Exact polynomial family ($w_M = (M, M, 1, M, 1, 1)$, $M \in \mathbb{N}_{\ge 1}$):**
   $$\Phi_{w_M}(R_6) = 2M^2 + 5M + 2, \qquad \Phi_{w_M}(H_6) = 8M,$$
   $$\Phi_{2, w_M}(R_6) = 8M, \qquad \Phi_{2, w_M}(H_6) = 2M^2 + 5M + 2, \qquad w_M(\mathrm{missing}(H_6)) = 4M.$$
   Moreover, `H_6` is **both** a global $\Phi_{w_M}$-minimizer and a global $\Psi_{w_M}^{(3)}$-minimizer across all 15 extensions in $\mathrm{Ext}_3(G_6)$ (checked at $M \in \{1, 100\}$).
3. **Consequences (verified for $M \in \{1, 2, 10, 100, 1000\}$):**
   * $\Phi_{w_M}(R_6) / \Phi_{w_M}(H_6) = \frac{M}{4} + \frac{5}{8} + \frac{1}{4M} \to +\infty$, and $\Phi_{w_M}(R_6) / (\Phi_{w_M}(H_6) + C w_M(\mathrm{missing}(H_6))) \to +\infty$ for **every** constant $C \ge 0$.
   * For **every** $\lambda \in [0, 1)$, $P_{\lambda, w_M}(R_6) - P_{\lambda, w_M}(H_6) = (1 - \lambda)(2M^2 - 3M + 2) > 0$ for all $M \ge 1$ (ratio $\to 1/\lambda$; in particular, the exact telescoping potential $\Psi_{w_M}^{(3)}$ at $\lambda = 1/2$ fails by factor $2$!).
   * Also killed on `G_6, H_6` for every $M \ge 1$: symmetric $\Phi_w(H) + \Phi_w(H^{\mathrm{op}})$, symmetric $\Psi_w^{(3)}$, quadratic $\sum_v w(v) b_w(S_v)^2$, unweighted-in-$v$ sum $\sum_v (b_2 + b_3 - 2 b_1)$, and multiplicative $\prod_v (b_2 + b_3) \ge \prod_v (2 b_1)$.
4. **Additional explicit finite walls verified in `verify_b1.py` Block 5:**
   * **$\lambda = 1$ ($\Phi_{12}(R) \le \Phi_{12}(H)$):** fails on `n = 5` non-SC (`4 > 3`) and on an explicit **`n = 8` strongly connected** maximal `Ext_3` witness (`20 > 19`).
   * **Unweighted `b_1(R) ≤ b_1(H) + anti(H)`:** fails on an explicit **`n = 10`** maximal `Ext_3` witness (`23 > 13 + 9`).
   * **Scale-invariant ratio & weighted-ratio potentials:** fail on a live **`n = 7` strongly connected** `QFree(3)` witness (`avg_ratio = w_ratio = 23/28 < 1`).
   * **Universal minimizer failure for $\Psi^{(3)}$:** on `G_7` (`|Ext_3| = 44`), **all 2 / 2** global $2\Psi^{(3)}$-minimizers fail (`31 < 32`).

*Open structural question surviving all walls:* Across all `400` random SC `QFree(3)` trials (200 unweighted, 200 skewed weighted) iterated under $H \mapsto (G \setminus H)^+$ (322 hit fixed points $R^+ = H$), **`∃ v` with $b_2(R_v) + b_3(R_v) \ge 2 b_1(R_v)$ held 400 / 400 times** — even when every additive, symmetric, quadratic, multiplicative, and ratio average over $v$ failed! Finding a *non-averaging* (e.g., extremal/$\arg\min_v b_w(R_v)$-style or matroid/exchange-based) mechanism that extracts that single good vertex $v$ from the fixed point $H = (G \setminus H)^+$ — without averaging with $\Phi_w$ — is the sharpest open path left for `SNC(3)` via Left-Galois residuals.

---

## 5. Independent Verification Ledger

```text
python -B C:\Users\briel\code\datg\tools\audit_zero_float.py C:\Users\briel\code\datg\studies\targets\ch\helium_b1_sncq_shearer_cover\verify_b1.py
[AST PASS] C:\Users\briel\code\datg\studies\targets\ch\helium_b1_sncq_shearer_cover\verify_b1.py (10866 AST nodes, 0 floats, 0 `/`, stdlib-only)
[RUN PASS] C:\Users\briel\code\datg\studies\targets\ch\helium_b1_sncq_shearer_cover\verify_b1.py (exit 0, 0 warnings, 0 __pycache__)
```

* **Files created/modified:** Strictly inside `studies/targets/ch/helium_b1_sncq_shearer_cover/` (`report.md`, `verify_b1.py`). Zero edits to any `.lean` file, `Core.lean`, `README.md`, `treatise/`, `papers/`, or other study folders.
