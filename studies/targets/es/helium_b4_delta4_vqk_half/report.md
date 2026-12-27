# Helium B4 · Exact $\Delta^- \le 4 \Rightarrow v_{\mathrm{QK}}(D) \le \frac12$ (Anti-Zeno Discovery Report)

**Agent:** Helium B4 (Wave B — Anti-Zeno Open-Conjecture Discovery)
**Date:** 27 December 2026
**Scope & Isolation:** All deliverables live strictly inside `studies/targets/es/helium_b4_delta4_vqk_half/`:
- [`report.md`](report.md)
- [`verify_b4.py`](verify_b4.py) — pure Python stdlib (`fractions`, `itertools`, `math`, `random`), zero floats, zero complex literals, zero raw `/`, `10,776` AST nodes audited (`ALL PASSED`, exit `0`, `0` warnings, `0` `__pycache__`), `13,663` exact checks/instances passing.

**Standing conventions (absorbing):** Digraphs $D = (V, A)$ are finite, loopless, and sink-free ($\forall v,\, d^+(v) \ge 1$) unless sinks are explicitly permitted; digons ($u \leftrightarrow v$) are allowed and out-degree $\Delta^+$ is unbounded. Write $I_D(X) = \{u : \exists x \in X,\, u \to x\}$, $O_D(X) = \{u : \exists x \in X,\, x \to u\}$, $B_D(X) = X \cup I_D(X)$, and $B_D^2 = B_D \circ B_D$. A quasi-kernel (QK) is an independent set $Q$ with $B_D^2(Q) = V$. Define:
$$v_{\mathrm{QK}}(D) := \max_{w \in \Delta(V)} \min_{Q \in \mathcal{QK}(D)} w(Q) = \min_{\mu \in \Delta(\mathcal{QK}(D))} \max_{v \in V} \Pr_\mu[v \in Q], \qquad \gamma_{\mathrm{cov}}(H) := \min_{f \in \Delta(V(H))} \max_{Q \in \mathcal{QK}(H)} f(B_H(Q)).$$

---

## Executive Verdict (Brutal Honesty)

**GENUINELY OPEN.** This study finds **neither** a complete proof of unrestricted $\Delta^-(D) \le 4 \Rightarrow v_{\mathrm{QK}}(D) \le \frac12$ **nor** a genuine finite counterexample with $\Delta^-(D) \le 4$ and $v_{\mathrm{QK}}(D) > \frac12$. Per the Anti-Zeno rule, no intermediate constant improvement over `Astra #116`'s $\frac{19}{30}$ (e.g., $\frac{18}{29}$ or $0.58$) is pursued.

What **is** established rigorously here:
1. **Exact Reduction & Counterexample Atlas (Theorem 1 + exact computations):** Proves that $\gamma_{\mathrm{cov}}(H) \ge \frac12$ on all **strong** $\Delta^-(H) \le 3$ digraphs is **necessary** for $\Delta^-(D) \le 4 \Rightarrow v_{\mathrm{QK}}(D) \le \frac12$ (and equivalent to $\gamma_{\mathrm{cov}}(H) \ge \frac12$ on all $\Delta^-(H) \le 3$ digraphs with sinks and digons allowed), isolates the **exact lifting obstruction** preventing trivial sufficiency, and establishes **0 counterexamples** across all tested $\Delta^- \le 3$ and $\Delta^- \le 4$ families. The extremal $\gamma_{\mathrm{cov}}$ sequence across all tested circulants/Cayley/random families is the regular-tournament sequence $\frac23$ ($C_3$, $\Delta^- = 1$), $\frac35$ ($T_5$, $\Delta^- = 2$), $\frac47$ ($QR_7$ and $T_7^{\mathrm{rot}}$, $\Delta^- = 3$).
2. **Weighted Minimum-QK Extra-Predecessor Theorem at $\Delta^- \le 4$ (Theorem 2 — bypasses the $QR_7$ KP barrier!):** Shows that for any independent-supported weight $w \in \Delta(S)$ and any minimum-weight QK $Q$ with minimal direct-cover core $P \subseteq Q$ and $X_S = (Q \setminus P) \cap S$, every chosen exit $v \in T = \mathrm{ex}(X_S) \subseteq F = V \setminus B_D(Q)$ has an extra predecessor in $P$ and satisfies $d^-_F(v) \le 3 - |\{x \in X_S : \mathrm{ex}(x) = v\}| \le 2$. Hence $T_{\mathrm{asym}}$ is **2-colorable (no Brooks, no $QR_7$!)**, yielding the exact replacement inequality $w(R \cap S_F) \ge w(P_S \cap I_D(R)) + w(X_S \cap B_D^2(R))$ for all $R \in \mathcal{QK}(D[F])$, the exact two-color bound $w(X_S) \le 2 w(S_F)$, and a 10-line $QR_7$-free proof of $w(Q) \le \frac23$ whenever $P_S = \varnothing$. Isolates the **exact two remaining obstructions** to closing $w(Q) \le \frac12$ via this route: nonzero $w(P_S)$ and potential sinks in $S_F$ inside $F \setminus B_F(K_i)$.
3. **Weighted Anchor-$v$ Identity & 3-Line Tournament Theorem (Theorem 3):** Exact algebraic identity $\sum_v f(v)(f(B_H(v)) - f(O_H(v) \setminus B_H(v))) = \sum_v f(v)^2 + 2\sum_{u \leftrightarrow v} f(u)f(v) > 0$ valid for every loopless digraph $H$ and $f \ne 0$, giving a 3-line deterministic proof of $\gamma_{\mathrm{cov}}(T) > \frac12$ on all tournaments $T$ (strictly for $f > 0$).
4. **Exact Subclass Closures at $v_{\mathrm{QK}}(D) \le \frac12$ (and $\gamma_{\mathrm{cov}}(H) \ge \frac12$):** Lists every clean maximal subclass proved unconditionally to exact $\frac12$ (Section 4).
5. **Four Exact-Rational Refutations of Natural Non-KP Randomized Proof Routes (Theorem 4):** Kills uniform random-order Chvátal–Lovász (`CL`, $\to 0$ at $\Delta^- = 2$; `CL+maxIS`, $\to \frac18$ at $\Delta^- = 3$), weighted Plackett–Luce CL (`PL_f_CL`, exact $\frac49$ at $n = 6, \Delta^- = 3$), and weighted Plackett–Luce CL with recursive rescue (`PL_f_CL_rescue`, exact $\frac49$ at $n = 6, \Delta^- = 3$ digon; exact $\frac13$ at $n = 6, \Delta^- = 4$ strong; **exact $\bigl(\frac{2m}{3m-1}\bigr)^2 = \frac{49}{100}$ on a 15-vertex oriented tournament $s + T_7 + Z_7$**, tending to $\frac{7}{16}$ when optimized over $a = m/3$!). Also notes the exact `K_3^{\leftrightarrow}` pigeonhole survival at $\Delta^- \le 3$ and records `PL_f_CL_rescue` on **oriented $\Delta^- \le 3$** and **`Anchor-v` Combo** as unbroken empirically but unproved.

---

## 1. Exact Reduction & Lifting Obstruction

### Theorem 1 (Strong Reduction, Private-Source Necessity, & $\Delta^- \le 2$ Base Case)
Let $d \ge 1$ and $c \in (0, 1]$.
1. *(Strong reduction for $\gamma_{\mathrm{cov}}$.)* $\gamma_{\mathrm{cov}}(H) \ge c$ holds for every finite nonempty loopless digraph $H$ with $\Delta^-(H) \le d$ (sinks and digons allowed) **if and only if** it holds for every **strongly connected** loopless digraph $H$ with $\Delta^-(H) \le d$.
   - *Proof.* The "only if" direction is trivial. For "if", induct on $|V(H)|$. If $H$ is strong, apply the hypothesis. Otherwise choose a sink strongly connected component $C \subsetneq V(H)$ and sample $R_C \in \mathcal{QK}(H[C])$ from a distribution $\mu_C$ certifying $\gamma_{\mathrm{cov}}(H[C]) \ge c$. Let $H' := H - (C \cup I_H(R_C))$. Then $\Delta^-(H') \le d$ and $|V(H')| < |V(H)|$; if $H'$ is nonempty, independently sample $Q' \in \mathcal{QK}(H')$ from $\mu'$ certifying $\gamma_{\mathrm{cov}}(H') \ge c$ (else $Q' = \varnothing$). Since $C$ is a sink SCC there are no arcs from $R_C$ to $Q'$, and since $I_H(R_C)$ is deleted there are no arcs from $Q'$ to $R_C$; thus $Q := R_C \cup Q'$ is independent. Every vertex of $I_H(R_C)$ lies in $B_H(Q)$, every vertex of $C$ reaches $R_C$ within $2$ in $H[C]$, and every vertex of $H'$ reaches $Q'$ within $2$ in $H'$, so $Q \in \mathcal{QK}(H)$. For $v \in C$, $\Pr[v \in B_H(Q)] \ge \Pr[v \in B_{H[C]}(R_C)] \ge c$. For $v \in V(H) \setminus C$, writing $p = \Pr[v \in I_H(R_C)]$, we have $\Pr[v \in B_H(Q)] \ge p \cdot 1 + (1 - p) \cdot c \ge c$. $\blacksquare$
2. *(Private-source necessity for $\Delta^- \le 4 \Rightarrow v_{\mathrm{QK}} \le \frac12$.)* For any finite sink-free loopless digraph $H$ with $\Delta^-(H) \le 3$, form $\mathrm{PS}(H)$ by attaching one private source $s_v \to v$ ($d^-(s_v) = 0, d^+(s_v) = 1$) for each $v \in V(H)$. Then $\mathrm{PS}(H)$ is sink-free with $\Delta^-(\mathrm{PS}(H)) \le 4$, and for every weight $f \in \Delta(V(H))$ extended to $S = \{s_v\}$ (zero on $V(H)$),
   $$\min_{Q \in \mathcal{QK}(\mathrm{PS}(H))} f(Q) = \min_{Q_H \in \mathcal{QK}(H)} f(V(H) \setminus B_H(Q_H)) = 1 - \max_{Q_H \in \mathcal{QK}(H)} f(B_H(Q_H)).$$
   Hence $v_{\mathrm{QK}}(\mathrm{PS}(H)) \ge 1 - \gamma_{\mathrm{cov}}(H)$. In particular, $\Delta^-(D) \le 4 \Rightarrow v_{\mathrm{QK}}(D) \le \frac12$ **implies** $\Delta^-(H) \le 3 \Rightarrow \gamma_{\mathrm{cov}}(H) \ge \frac12$ (even with sinks and digons allowed, by part 1).
   - *Proof.* Since each $s_v$ is a source with unique out-neighbor $v$, any $Q \in \mathcal{QK}(\mathrm{PS}(H))$ restricts to $Q_H := Q \cap V(H) \in \mathcal{QK}(H)$ (no path between vertices of $V(H)$ passes through $S$). Deleting a redundant $s_v$ never harms absorption of other vertices; $s_v$ reaches $Q_H$ within $2$ iff $v \in B_H(Q_H)$, so the minimum-weight extension adds precisely $\{s_v : v \notin B_H(Q_H)\}$. $\blacksquare$
3. *(Exact base case $\Delta^- \le 2$.)* Every finite nonempty loopless digraph $H$ with $\Delta^-(H) \le 2$ (sinks and digons allowed) satisfies $\gamma_{\mathrm{cov}}(H) \ge \frac12$.
   - *Proof.* By `Astra #114`'s Two-Color Lemma, $V(H) = K_1 \sqcup K_2$ with each $H[K_i]_{\mathrm{asym}}$ acyclic, hence kernel-perfect. By the Target Lemma, there exist $Q_1, Q_2 \in \mathcal{QK}(H)$ with $K_i \subseteq B_H(Q_i)$. The uniform mixture $\frac12 \delta_{Q_1} + \frac12 \delta_{Q_2}$ covers every vertex in $B_H(Q)$ with probability at least $\frac12$. $\blacksquare$

**Exact Lifting Obstruction (why Theorem 1(2) is necessary, not trivially sufficient):**
Given sink-free $\Delta^-(D) \le 4$ and independent $S$, pick one exit $e(s) \in O_D(s)$ per $s \in S$ and set $T := e(S)$ ($\Delta^-(D[T]) \le 3$). Given $R \in \mathcal{QK}(D[T])$, attempting to lift $R$ to $D$ via a QK $Q_1$ of $V \setminus B_D(R)$ and $Q := Q_1 \cup (R \setminus I_D(Q_1))$ keeps $Q \in \mathcal{QK}(D)$ and preserves $R \subseteq B_D(Q)$, **but can lose direct coverage of $I_{D[T]}(R \cap I_D(Q_1))$**. Verified explicitly in `verify_b4.py` Suite 1 (`n = 17, Δ⁻ = 4`, $S \to QR_7 \to C_3$): $R = \{0\}$ covers $B_{QR_7}(\{0\}) = \{0, 3, 5, 6\}$ (size $4$), while $Q_1 = \{u_0\}$ (with $0, 1, 2 \to u_0$) drops $0$, leaving $B_D(Q) \cap QR_7 = \{0, 1, 2\}$ (size $3 < 4$, losing $\{3, 5, 6\}$).

*Lean 4.35 formalizability:* **Very High (direct).** Part 1 is ~40 lines over `HoleRotation.Digraph`; Part 2 is ~35 lines; Part 3 is ~15 lines reusing `IndegreeFive.target_lemma_on_asym_acyclic` and `Astra #114`'s two-color lemma.

---

## 2. Exact Counterexample Hunt & Extremizer Atlas

### 2.1. Exact Verified Results (`verify_b4.py`, Suites 1–3)

No counterexample to $\Delta^-(D) \le 4 \Rightarrow v_{\mathrm{QK}}(D) \le \frac12$ (nor to the necessary condition $\Delta^-(H) \le 3 \Rightarrow \gamma_{\mathrm{cov}}(H) \ge \frac12$) exists in any class checked. By `Astra #116` (`deltaIn_le_five_q2_le_half`), every **vertex-transitive** digraph with $\Delta^-(D) \le 4$ (even $\le 5$) already satisfies $v_{\mathrm{QK}}(D) = q_2(D)/|V| \le \frac12$.

| Family | Exact Method | Count | Worst Value Found | Extremizer |
| :--- | :--- | ---: | :--- | :--- |
| Oriented 2-in-reg circulants ($n = 5..15$) | Exact $\max_Q |B(Q)|/n$ | 56 | $\mathbf{3/5}$ (`0.600`) | $T_5 = \mathrm{Cay}(\mathbb{Z}_5, \{1, 2\})$ |
| Oriented 3-in-reg circulants ($n = 7..15$) | Exact $\max_Q |B(Q)|/n$ | 128 | $\mathbf{4/7}$ (`0.571`) | $T_7^{\mathrm{rot}} = \mathrm{Cay}(\mathbb{Z}_7, \{1, 2, 3\})$ (and $QR_7$) |
| Digon 3-in-reg circulants ($n = 4..12$) | Exact $\max_Q |B(Q)|/n$ | 61 | $2/3$ (`0.667`) | $\mathrm{Cay}(\mathbb{Z}_6, \{1, 2, 3\})$ |
| Cubic residue $\mathrm{Cay}(\mathbb{Z}_{13}, \{1,3,9\})$ | Exact $\max_Q |B(Q)|/n$ | 1 | $10/13$ (`0.769`) | — |
| Cubic residue $\mathrm{Cay}(\mathbb{Z}_{19}, \{1,7,11\})$ | Exact $\max_Q |B(Q)|/n$ | 1 | $13/19$ (`0.684`) | — |
| Non-abelian $\mathrm{Cay}(G_{21}, S)$, $|S|=3$ | Exact $\max_Q |B(Q)|/n$ | 2 | $5/7$ (`0.714`) | $S = \{(0,1),(1,1),(3,1)\}$ |
| Cross-linked $2 \times QR_7$ ($\Delta^- = 3$, all 7 shifts) | Exact int FP / Simplex | 7 | all $\ge 1/2$ | — |
| Deterministic random $\Delta^- \le 3$ ($n = 7..14$) | Exact int FP / Simplex | 143 | all $\ge 1/2$ | `0` unknowns, `0` violations |
| Private-source lifts $\mathrm{PS}(C_3), \mathrm{PS}(T_5), \mathrm{PS}(QR_7), \mathrm{PS}(T_7^{\mathrm{rot}})$ | Exact Simplex + primal witness | 4 | $v_{\mathrm{QK},S} = \mathbf{3/7}$ | $\mathrm{PS}(QR_7)$, $\mathrm{PS}(T_7^{\mathrm{rot}})$ ($n = 14, \Delta^- = 4$) |

### 2.2. Additional Exploratory Sweeps (not re-run inside `verify_b4.py`, 0 counterexamples)

During discovery we also ran larger exploratory zero-float sweeps (scratch scripts deleted after consolidation):
- 2,425 canonical connected oriented 3-in-regular circulants ($n = 7..21$, exhaustive for $n \le 15$, 400+/order for $n = 16..21$): worst $\gamma_{\mathrm{cov}} = 4/7$ ($n = 7$).
- 86 canonical connected digon 3-in-regular circulants ($n = 4..14$): worst $2/3$.
- 1,140 random $\Delta^- \le 3$ digraphs ($n = 7..16$, oriented & digons, exact 3-in-reg & non-reg): 100% certified $\gamma_{\mathrm{cov}} \ge \frac12$, `0` unknowns.
- `QR_7`-, `2×QR_7`-, and `C_{13}`-seeded mutations and hill-climbing minimizing $\gamma_{\mathrm{cov}}$ ($\Delta^- \le 3$, $n = 7..14$): worst $4/7$ (`3/5` from random starts).
- Skewed hub-out-degree random $\Delta^- \le 3$ ($n = 17..25$, sampled maximal QKs): worst sampled $\max |B(Q)|/n = 16/17$.
- Direct $\Delta^- \le 4$ adversarial $v_{\mathrm{QK}}$ sweeps: 2-layer $S \to QR_7 \to U$ knockouts ($U \in \{C_3, C_4, C_5, QR_7, k\times C_2, k\times C_3\}$), strong 3-layer $S \to QR_7 \to U \to S$, $QR_7 + \text{leaves} + 1..4\text{ ports}$, skewed $S \leftrightarrow T$, mixed-multiplicity sources, and random hill-climbing ($n = 6..11$): max lower bound found was $3/7$ on $QR_7$-based families (and $17/37 < \frac12$ on random $n = 6$).

**Observed regular-tournament pattern:** Across all tested digraphs, $\inf\{\gamma_{\mathrm{cov}}(H) : \Delta^-(H) \le d\}$ matches the regular $(2d+1)$-tournament value $\frac{d+1}{2d+1}$ for $d = 1$ ($\frac23$), $d = 2$ ($\frac35$), and $d = 3$ ($\frac47$).

---

## 3. Proved Theorems (Non-KP Mechanisms)

### Theorem 2 (Weighted Minimum-QK Extra-Predecessor Theorem at $\Delta^- \le 4$)
Let $D = (V, A)$ be a finite loopless sink-free digraph with $\Delta^-(D) \le 4$, and let $w : V \to \mathbb{R}_{\ge 0}$ be supported on a nonempty independent set $S \subseteq V$ ($\sum_{s \in S} w(s) = W > 0$). Let $Q \in \mathcal{QK}(D)$ be a **minimum-weight** QK ($w(Q) \le w(Q')$ for all $Q' \in \mathcal{QK}(D)$). Set:
- $A := I_D(Q)$, $F := V \setminus B_D(Q)$;
- $P \subseteq Q$ inclusion-minimal with $I_D(P) = A$, and $X := Q \setminus P$;
- $P_S := P \cap S$, $X_S := X \cap S$, $S_F := S \cap F$.

For every $x \in X_S$, we have $O_D(x) \subseteq F$: no arc goes to $Q$ by independence, and if $x \to a \in A = I_D(P)$, then $Q \setminus \{x\}$ remains a QK (since $x$ is absorbed via $x \to a \to P$ and all of $A$ is still covered by $P$) of strictly smaller weight $w(Q) - w(x) < w(Q)$. Since $D$ is sink-free, assign each $x \in X_S$ one exit $\mathrm{ex}(x) \in O_D(x) \subseteq F$, and define
$$T := \{\mathrm{ex}(x) : x \in X_S\} \subseteq F, \qquad k(v) := |\{x \in X_S : \mathrm{ex}(x) = v\}|, \qquad m(v) := \sum_{\substack{x \in X_S \\ \mathrm{ex}(x) = v}} w(x).$$

Then:
1. *(Extra-Predecessor Lemma — bypasses $QR_7$!)* Every $v \in T$ satisfies $w(v) = 0$ (since $S$ is independent and $v$ receives an arc from $X_S \subseteq S$), has at least one predecessor in $P$, and therefore satisfies
   $$d^-_F(v) \;\le\; 4 - 1 - k(v) \;=\; 3 - k(v) \;\le\; 2.$$
   In particular, $\Delta^-(D[T]) \le 2$.
   - *Proof.* If $v \in T$ had no predecessor in $P$, let $Q' := \{v\} \cup (Q \setminus I_D(v))$. Since $v \in F$ sends no arcs to $Q$, $Q'$ is independent. It contains all of $P$, absorbs removed members of $Q$ directly via $v$, absorbs $A$ directly via $P$, and absorbs $F$ within $2$ via $A \to P$. Thus $Q' \in \mathcal{QK}(D)$ with $w(Q') \le w(Q) - m(v) + w(v) = w(Q) - m(v) < w(Q)$, contradicting minimality. Disjointness of $P$, $X_S$, and $F$ gives $d^-_F(v) \le d^-_D(v) - 1 - k(v) \le 3 - k(v) \le 2$. $\blacksquare$
2. *(Weighted Replacement Inequality.)* For **every** $R \in \mathcal{QK}(D[F])$,
   $$w(R \cap S_F) \;\ge\; w\bigl(P_S \cap I_D(R)\bigr) + w\bigl(X_S \cap B_D^2(R)\bigr) \;\ge\; w\bigl(P_S \cap I_D(R)\bigr) + \sum_{v \in B_F(R)} m(v).$$
   - *Proof.* Put $U := P \cap I_D(R)$, $X_2 := X \cap B_D^2(R)$, and $Q_{\mathrm{new}} := R \cup (P \setminus U) \cup (X \setminus X_2)$. Since $R \subseteq F$ sends no arcs to $Q$, and $P \setminus U, X \setminus X_2$ avoid $I_D(R)$, $Q_{\mathrm{new}}$ is independent. Every $u \in U$ reaches $R$ in $1$ step, every $x \in X_2$ reaches $R$ within $2$, every $a \in A = I_D(P)$ reaches $P \setminus U$ in $1$ or $U \to R$ in $2$, and every $v \in F$ reaches $R$ within $2$ inside $D[F]$. Thus $Q_{\mathrm{new}} \in \mathcal{QK}(D)$. Minimality $w(Q_{\mathrm{new}}) \ge w(Q)$ cancels common terms and yields the first inequality; the second holds because $x \in X_S$ with $\mathrm{ex}(x) \in B_F(R)$ lies in $B_D^2(R)$. $\blacksquare$
3. *(Brooks-free, $QR_7$-free Two-Color Consequences.)* Since $\Delta^-(D[T]) \le 2$, `Astra #114`'s Two-Color Lemma partitions $T = K_1 \sqcup K_2$ into two asymmetric-acyclic (hence KP) sets. Applying the Target Lemma inside $D[F]$ to $K_1$ and $K_2$ yields $R_1, R_2 \in \mathcal{QK}(D[F])$ with $K_i \subseteq B_F(R_i)$. Summing part (2) gives:
   $$w(X_S) = m(K_1) + m(K_2) \;\le\; w(R_1 \cap S_F) + w(R_2 \cap S_F) \;\le\; 2 w(S_F).$$
   Consequently:
   - If $w(S_F) = 0$, then $w(X_S) = 0$ (all positive weight in $Q$ sits in $P_S$).
   - If $w(P_S) = 0$ (e.g., whenever $Q$ avoids predecessors of $S$, or whenever $S$ consists of sources $d^-(s) = 0$), then $w(Q) = w(X_S) \le 2 w(S_F) \le 2(W - w(Q))$, hence **$w(Q) \le \frac23 W$** — proved in ~10 lines without Brooks' theorem or $QR_7$ case analysis!
   - If moreover $w(P_S) = 0$ and for each $i \in \{1, 2\}$ there exists $M_i \in \mathcal{QK}(D[F \setminus B_F(K_i)])$ with $w(M_i) \le \frac12 w(S_F)$, then lifting $M_i$ with a kernel $L_i$ of $K_i \setminus I_F(M_i)$ (noting $w(L_i) = 0$ since $K_i \subseteq T$ is disjoint from $S$) gives $R_i = M_i \cup L_i \in \mathcal{QK}(D[F])$ with $K_i \subseteq B_F(R_i)$ and $w(R_i \cap S_F) = w(M_i) \le \frac12 w(S_F)$, whence $w(X_S) \le w(S_F) \le W - w(X_S)$ and **$w(Q) \le \frac12 W$**.

**Exact Obstructions Identified in Theorem 2:** Closing $v_{\mathrm{QK}}(D) \le \frac12$ via Theorem 2(3) fails at exactly two points:
1. $w(P_S) > 0$: the bound $w(X_S) \le 2(W - w(P_S) - w(X_S))$ rearranges to $2w(P_S) + 3w(X_S) \le 2W$, which cannot refute $w(P_S) > \frac12 W, w(X_S) = 0$.
2. Sinks in $F \setminus B_F(K_i)$: even when $w(P_S) = 0$ (e.g., source-supported $S$), a vertex $s \in S_F$ can become a sink of $F \setminus B_F(K_i)$ (exiting to $A$ or $I_F(K_i)$), preventing an inductive $w(M_i) \le \frac12 w(S_F)$ bound inside $F \setminus B_F(K_i)$.

*Verification:* `verify_b4.py` Suite 4 verifies parts (1)–(3) exactly on **2,704 instances**: all 2,401 sink-free labeled 4-vertex digraphs, 300 deterministic 5–8 vertex $\Delta^- \le 4$ digraphs, plus $\mathrm{PS}(C_3), \mathrm{PS}(T_5), \mathrm{PS}(QR_7)$ (where $T, X_S, S_F$ are all simultaneously nonempty with $|T| = 1, 2, 3$ and $d^-_F(v) \le 2$ verified across all QKs of $D[F]$).

*Lean 4.35 formalizability:* **Very High (direct).** Directly mirrors the already-formalized `IndegreeFive.min_qk_pruning_engine` in `DATG/Targets/ES/IndegreeFive.lean`, replacing cardinality `ℕ` weights with `ℚ`/`ℝ` weights and skipping heavy-graph contraction.

### Theorem 3 (Weighted Anchor-$v$ Identity & 3-Line Tournament Theorem)
1. For every finite loopless digraph $H = (V, A)$ (digons and sinks allowed, unbounded $\Delta^-$) and every $f : V \to \mathbb{R}_{\ge 0}$,
   $$\sum_{v \in V} f(v)\Bigl(f(B_H(v)) - f\bigl(O_H(v) \setminus B_H(v)\bigr)\Bigr) \;=\; \sum_{v \in V} f(v)^2 + 2 \sum_{\{u, v\}:\, u \leftrightarrow v} f(u) f(v).$$
   In particular, for $f \ne 0$, there exists $v^* \in \mathrm{supp}(f)$ with $f(B_H(v^*)) > f(O_H(v^*) \setminus B_H(v^*))$.
   - *Proof.* Expand the left-hand side: diagonal terms give $\sum_v f(v)^2$; an asymmetric arc $u \to v$ contributes $+f(u)f(v)$ when indexing $v$ and $-f(u)f(v)$ when indexing $u$, canceling to $0$; a digon $u \leftrightarrow v$ satisfies $u \in I_H(v) \subseteq B_H(v)$ and $u \notin O_H(v) \setminus B_H(v)$, contributing $+f(u)f(v)$ at both endpoints for $+2f(u)f(v)$. $\blacksquare$
2. *(3-line tournament corollary.)* For every finite nonempty tournament $T$ and every $f \in \Delta(V(T))$, the vertex $q := \arg\max_{v \in V(T)} (f(B_T(v)),\, d^-_T(v))$ is an absorbing king ($\{q\} \in \mathcal{QK}(T)$) with $f(B_T(q)) \ge \frac12 + \frac12\sum_v f(v)^2 > \frac12$.
   - *Proof.* By (1) with no digons, $\sum_v f(v)(2f(B_T(v)) - 1) = \sum_v f(v)^2 > 0$, so the maximum satisfies $f(B_T(q)) \ge \frac12 + \frac12\sum_v f(v)^2 > \frac12$. If some $y \in O_T(q)$ failed to reach $q$ in $2$ steps, then $y$ beats no member of $I_T(q)$, so $O_T(y) \subseteq O_T(q) \setminus \{y\}$ and $B_T(y) \supseteq B_T(q) \cup \{y\}$, yielding $f(B_T(y)) \ge f(B_T(q))$ and $d^-_T(y) > d^-_T(q)$, contradicting the choice of $q$. $\blacksquare$

*(Verified in `verify_b4.py` Suite 5 on all 4,096 labeled 4-digraphs with $f = [1, 2, 3, 5]$ and all 1,024 labeled 5-tournaments $\times$ 3 weights.)*

*Lean 4.35 formalizability:* **Trivial (~25 lines).**

---

## 4. Clean Maximal Subclasses with Exact $v_{\mathrm{QK}}(D) \le \frac12$ (and $\gamma_{\mathrm{cov}}(H) \ge \frac12$)

| Subclass | Exact Bound | Proof Mechanism | Status |
| :--- | :--- | :--- | :--- |
| **$\Delta^-(D) \le 3$** (digons, unbounded $\Delta^+$) | $v_{\mathrm{QK}}(D) \le \frac12$ | Two-Color Lemma + Target Lemma | Proved (`Astra #114`, Lean) |
| **$\Delta^-(H) \le 2$** (digons & sinks allowed) | $\gamma_{\mathrm{cov}}(H) \ge \frac12$ | Two-Color Lemma + Target Lemma (Thm 1(3)) | Proved here (Lean-ready) |
| **$\chi(D) \le 4$** (incl. planar, outerplanar, bipartite, 3/4-col.; any $\Delta^-$) | $v_{\mathrm{QK}}(D) \le \frac12$, $\gamma_{\mathrm{cov}} \ge \frac12$ | Two disjoint bipartite (KP) pairs | Proved (classic / `Coverage`) |
| **$\vec{\chi}(D_{\mathrm{asym}}) \le 2$** (incl. $\Delta^-(D_{\mathrm{asym}}) \le 2$, hence $\delta^-_{\mathrm{digon}}(D) \ge 2$ at $\Delta^- \le 4$) | $v_{\mathrm{QK}}(D) \le \frac12$, $\gamma_{\mathrm{cov}} \ge \frac12$ | Two asymmetric-acyclic (KP) parts | Proved (`Coverage` / `Neon #9`) |
| **$\alpha(D) \le 6$** (any $\Delta^-$) | $v_{\mathrm{QK}}(D) \le \frac12$ | Any 6 target verts split into 2 KP parts | Proved (`Astra #114`) |
| **Vertex-transitive $\Delta^-(D) \le 4$** (in fact $\le 5$) | $v_{\mathrm{QK}}(D) \le \frac12$ | $v_{\mathrm{QK}} = q_2/n \le \frac12$ | Proved (`Astra #116`, Lean) |
| **Tournaments** (any order) | $\gamma_{\mathrm{cov}}(T) > \frac12$ | Thm 3(2) weighted absorbing king | Proved here (3 lines, Lean-ready) |
| **$\Delta^-(D) \le 4$, $w$ with $P_S = \varnothing$** (e.g., source-supported $w$) | $w(Q) \le \frac23$ | Thm 2(3), Brooks-free & $QR_7$-free | Proved here (Lean-ready) |

Note honestly: **unrestricted $\Delta^- \le 4$ oriented**, **$4$-in-regular (non-VT)**, and **$C_3$-free $\Delta^- \le 4$** remain open for exact $v_{\mathrm{QK}}(D) \le \frac12$ (and likewise $\Delta^- \le 3$ oriented / 6-colorable remains open for exact $\gamma_{\mathrm{cov}}(H) \ge \frac12$ beyond the $\frac{11}{30}$ KP floor).

---

## 5. Exact-Rational Refutations of Natural Non-KP Randomized Mechanisms

We tested four progressively stronger randomized ordering algorithms designed to prove $\gamma_{\mathrm{cov}}(H) \ge \frac12$ directly (bypassing the $QR_7$ KP ceiling of $\frac37$, since all of them give $\frac47$ on uniform $QR_7$). **Every one of the first three is refuted exactly in `verify_b4.py` Suite 6:**

### Theorem 4 (Exact Refutations)
1. **Uniform random-order Chvátal–Lovász (`CL`) and `CL+maxIS`:**
   - On the sink-free $\Delta^- = 2$ family $G_m^{\mathrm{CL}}$ (`x → y_1..y_m`, each `y_i → (a_i ↔ b_i)`), every $y_i$ is always dropped by its sink-SCC digon, and $y_i$ deletes $x$ iff $\pi(y_i) < \min(\pi(x), \pi(a_i), \pi(b_i))$. By exact order-statistics integration (cross-checked at $m = 1, 2$ by exhaustive permutation enumeration):
     $$\Pr_\pi[x \in B(\mathrm{CL})] = \int_0^1 \left(\frac{2 + u^3}{3}\right)^m du \;\xrightarrow{m \to \infty}\; 0.$$
     At $m = 3$ ($n = 10$), this is exact **$\frac{31}{70} < \frac12$**; at $m = 10$, **$\frac{362046}{2947945} \approx 0.123$**.
   - Adding three source digons `3×C_2 → x` yields a sink-free $\Delta^- = 3$ family where `maxIS` restores $x$ iff none of the three predecessors lies in $Q$ (probability $\frac18$):
     $$\Pr_\pi[x \in B(\mathrm{CL+maxIS})] = \frac18 + \frac78 \int_0^1 \left(\frac{2 + u^3}{3}\right)^m du \;\xrightarrow{m \to \infty}\; \frac18.$$
     At $m = 4$ ($n = 19$), exact **$\frac{28}{65} < \frac12$**; at $m = 10$, **$\frac{783181}{3369080} \approx 0.232$**.

2. **Weighted Plackett–Luce Chvátal–Lovász (`PL_f_CL`: sample $v$ w.p. $f(v)/f(\mathrm{rem})$, delete $B(v)$, recurse, pop keeping $v$ iff $v \notin I(R)$):**
   - Refuted at **$n = 6, \Delta^- = 3$, sink-free** (with digons): `out_adj = [[3, 4], [0, 4], [3, 5], [1, 4, 5], [0, 1, 2, 5], [0, 3]]`, `f = [0, 0, 1, 1, 0, 1]` gives exact **$\mathbb{E}[f(B(Q))]/f(V) = \frac49 < \frac12$**. (Adding rescue lifts this specific graph to $\frac{13}{18}$.)

3. **Weighted Plackett–Luce CL with Recursive Rescue (`PL_f_CL_rescue`: when $v \in I(R)$, also recurse on $U = I_{\mathrm{active}}(v) \setminus (B(R) \cup O(R))$):**
   - **Exact inductive decomposition:** Conditioning on $v$ and $R$, the only negative term against $\frac12 F$ is $-\frac12 f(A_3)$, where $A_3 = I_{\mathrm{active}}(v) \cap (O(R) \setminus I(R))$. Tightness occurs already at $n = 4, \Delta^- = 2$ on `G_4` (`out_adj = [[1, 2], [2, 3], [0, 3], [0, 1]]`, `f = [1, 0, 1, 0]`, exact $\frac12$).
   - **Refuted at $n = 6, \Delta^- = 3$, sink-free (digon $1 \leftrightarrow 3$):** `out_adj = [[1, 3], [2, 3], [3], [1, 4], [1, 2], [0]]`, `f = [1, 1, 0, 1, 0, 0]` gives exact **$\frac49 < \frac12$** (branch $0 \mapsto \frac23$, branch $1 \mapsto \frac13$, branch $3 \mapsto \frac13$).
   - **Refuted at $n = 6, \Delta^- = 4$, strong ($K_3^{\leftrightarrow} + K_3^{\leftrightarrow}$ and $K_3^{\leftrightarrow} + C_3$):** `f = [1, 1, 1, 0, 0, 0]` gives exact **$\frac13 < \frac12$** on both! (By contrast, at $\Delta^- \le 3$, unique-spare-slot pigeonhole blocks $K_3^{\leftrightarrow}$ from achieving $A_3 = S \setminus \{v\}$ for all $v \in S$ when $f(W_v) = 0$; exhaustively checked across all 1,199 graphs of shape $K_3^{\leftrightarrow} + \{r_0, r_1, r_2\}$ with $\Delta^- \le 3$, exact worst $= \frac59$.)
   - **Refuted on oriented tournaments (unbounded $\Delta^-$) — exact closed-form family $s + T_m + Z_m$:** On $n = 1 + 2m$ vertices ($m \ge 3$ odd), let $s = 0$, $T_m = \{1..m\}$ (rotational regular $m$-tournament), and $Z_m = \{m+1..2m\}$ (rotational regular $m$-tournament), with arcs $s \to u_i$, $z_i \to s$, $u_i \to z_i$, $z_i \to u_j$ for $j \in O_{T_m}(u_i)$, and $u_j \to z_i$ for $j \in I_{T_m}(u_i)$. Set $f(s) = a = \frac{m-1}{2}$, $f|_{T_m} = 1$, $f|_{Z_m} = 0$. On any tournament, `PL_f_CL_rescue` reduces to `PL_tournament` (recurse on $O(v)$ until empty). Picking $s$ gives $a + \frac{m+1}{2}$; picking any $u \in T_m$ always terminates in $Z_m$ (every $z \in Z_m$ misses $s$ and covers exactly $\frac{m+1}{2}$ vertices of $T_m$). Thus:
     $$\frac{\mathbb{E}[f(B(X))]}{F} \;=\; \frac{a\bigl(a + \frac{m+1}{2}\bigr) + m\frac{m+1}{2}}{(a + m)^2} \;=\; \left(\frac{2m}{3m - 1}\right)^2 \;\xrightarrow{m \to \infty}\; \frac49$$
     (and choosing $a = \frac{m}{3}$ yields infimum $\frac{7}{16} = 0.4375$). Verified by exact bitmask DP in `verify_b4.py` Suite 6: $m = 5$ ($n = 11$): $\frac{25}{49}$; **$m = 7$ ($n = 15$): $\frac{49}{100} < \frac12$**; **$m = 9$ ($n = 19$): $\frac{81}{169} < \frac12$**.

### Unbroken Empirically (Recorded Honestly as Open Algorithmic Candidates, NOT Proved)
- **`PL_f_CL_rescue` on *oriented* $\Delta^- \le 3$ digraphs:** Note that `oa_resc_d3` ($\frac49$) uses a digon and source `5 -> 0`, `K_3^{\leftrightarrow} + K_3^{\leftrightarrow}` uses digons and $\Delta^- = 4$, and $s + T_7 + Z_7$ uses $\Delta^- = 7$. On all 127 nonzero binary weights of $QR_7$, exact worst $= \frac{9}{16}$ (achieved on $\{0\} \cup O(0)$); on all 1,024 labeled 5-tournaments, exact worst $= \frac35$; in oriented $\Delta^- \le 3$ SA ($n = 6..10$), worst found $= \frac{11}{18}$.
- **`Anchor-v` Combo** (at each step compare `PL_f_CL_rescue` against keeping $\{v\} \cup R_2$ where $R_2$ recurses on $V \setminus (B(v) \cup O(v))$ whenever valid): lifts `oa_d3` ($\frac49 \to 1$), $K_3^{\leftrightarrow} + K_3^{\leftrightarrow}$ ($\frac13 \to 1$), and $s + T_7 + Z_7$ ($\frac{49}{100} \to \frac{7}{10}$); unbounded-digon SA worst found $= \frac23$.

---

## 6. Lean 4.35 Formalizability & Recommended Next Strike

| Result | Lean 4.35 Readiness | Notes |
| :--- | :--- | :--- |
| Theorem 1 (strong reduction, $\mathrm{PS}(H)$ necessity, $\Delta^- \le 2 \Rightarrow \gamma_{\mathrm{cov}} \ge \frac12$) | **Ready (~90 lines)** | Direct reuse of `HoleRotation.Digraph` + `target_lemma_on_asym_acyclic` |
| Theorem 2 (weighted extra-predecessor, replacement ineq., $w(X_S) \le 2 w(S_F)$, $P_S = \varnothing \Rightarrow w(Q) \le \frac23$) | **Ready (~130 lines)** | Mirrors `IndegreeFive.min_qk_pruning_engine` over `ℚ`/`ℝ` |
| Theorem 3 (Anchor-$v$ identity + 3-line tournament $\gamma_{\mathrm{cov}} > \frac12$) | **Ready (~25 lines)** | Elementary `Finset.sum` swap |
| Theorem 4 (all 3 exact refutations, incl. $s + T_7 + Z_7$) | **Ready (finite `decide`/exact)** | Small explicit digraphs, exact rational certificates |
| Full $\Delta^- \le 4 \Rightarrow v_{\mathrm{QK}} \le \frac12$ | **Open** | Next strike: attack `PL_f_CL_rescue` on **oriented $\Delta^- \le 3$** (try harder to break it first!) OR extend Theorem 2 to handle nonzero $w(P_S)$ via local exchange in $A = I_D(P_S)$ |

---

## 7. Exact Reproduction

```text
python -B tools/audit_zero_float.py studies/targets/es/helium_b4_delta4_vqk_half/verify_b4.py
```

Observed output:
- `[AST PASS] ... verify_b4.py (10776 AST nodes, 0 floats, 0 `/`, stdlib-only)`
- `ALL PASSED (13663 exact checks/instances, 0 failures, 0 floats, 0 raw `/`).`
- `[RUN PASS] ... verify_b4.py (exit 0, 0 warnings, 0 __pycache__)`
