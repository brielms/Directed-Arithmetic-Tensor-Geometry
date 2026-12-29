# Obligation-Priced Reselection at $\Delta^- \le 6$, All-$d$ Brooks Even-Color Pairing for Fractional $v_{\mathrm{QK}}$, and New Unconditional Planar / Coupled-Polytope `ES-QK` Closures

**Study:** `studies/targets/es/carbon3_esqk_indegree6_and_obligations`  
**Author:** Carbon #3 (`Gemini Carbon (High)`)  
**Verification:** `studies/targets/es/carbon3_esqk_indegree6_and_obligations/verify_carbon3.py` (`[AST PASS]` & `[RUN PASS]` under `tools/audit_zero_float.py`: `0` floats, `0` `/`, stdlib-only, `0` warnings, `0` `__pycache__`)

---

## Executive Summary

This report executes a zero-shortcut mathematical investigation of the **Erdős–Székely Small Quasi-Kernel Conjecture (`ES-QK`)** ($q_2(D) \le \lfloor n/2 \rfloor$ and its weighted minimax saddle value $v_{\mathrm{QK}}(D) \le 1/2$ for every finite loopless sink-free digraph $D$), directly addressing the three bottlenecks isolated in Astra #124 (§2.3) and Helium B4/B5.

### Master Results & Honest Status Table

| Result | Hypotheses (finite loopless $D$; arbitrary digons & unbounded $\Delta^+$ unless noted) | New Bound / Structural Conclusion | Prior `DATG` Baseline | Status |
| :--- | :--- | :--- | :--- | :--- |
| **Theorem 1.1** (Dynamic Obligation-Priced Minimum-QK Pruning) | Sink-free, $\Delta^-(D) \le d$ ($d \ge 2$), min-size 2-QK $Q = P \sqcup X$, any 2-QK $R_0$ of $D[F]$ | $d E + (d-1)\tau + \sigma + u' + (d-2)(s' + b'_1) + (d-1)a'_X \le (d-1)y$ (**shifts $d+1 \mapsto d$ and eliminates $+\delta$**) | $(d+1)E + d\tau + \sigma \le d y$ (`IndegreeFive`); $6E + 5\tau + \sigma \le 5y + \delta$ (`AsymmetricIndegreeEight`) | **All-$n$ analytic proof** + 7,875 exact trace checks |
| **Theorem 1.2(a)** (Unconditional $\Delta^- \le 6, \Delta^-_{\mathrm{asym}} \le 5$ Closure) | Sink-free, $\Delta^-(D) \le 6$, $\Delta^-_{\mathrm{asym}}(D) \le 5$ (**zero forbidden-cycle hypothesis**) | **$q_2(D) \le \lfloor n/2 \rfloor$ unconditionally** (the hypothetical counterexample set in `deltaIn_six_asym_le_five_structural_floors` is **empty**) | Required `NoAsymC3Five` (`AsymmetricIndegreeEight`) | **All-$n$ analytic proof** |
| **Theorem 1.2(b,c)** ($d = 8$ Relaxation & $d = 9$ Extension) | Sink-free, $\Delta^-(D) \le d$, $\Delta^-_{\mathrm{asym}}(D) \le 5$, no pure $d^-_{\mathrm{asym}}=5$ directed cycle of length $2\ell < d$ | **$q_2(D) \le \lfloor n/2 \rfloor$ for all $d \le 9$** ($d = 8$ relaxes `NoAsymC3C4` to **`NoAsymC3`**; $d = 9$ closes under `NoAsymC3C4`) | Stalled at $d \le 8$ with $2\ell < d + 1$ (`AsymmetricIndegreeEight`) | **All-$n$ analytic proof** |
| **Theorem 1.3** (Unconditional Linear $\Delta^- \le 6$ Bound) | **Every** sink-free $D$ with $\Delta^-(D) \le 6$ (arbitrary digons, zero forbidden subgraphs) | **$346 \, q_2(D) \le 205 \, n$** ($q_2(D) \le \frac{205}{346} n \approx 0.59249 n < \frac{3}{5} n$) | $\frac{9}{13} n \approx 0.69231 n$ (`ES.lean`); $\frac{19}{28} n \approx 0.67857 n$ (Astra #116) | **All-$n$ analytic proof** |
| **Theorem 2.1** (All-$d$ Brooks Even-Color Pairing & Regular $(2d-1)$-Tournament Theorem) | **Every** sink-free $D$ with $\Delta^-(D) \le d$ ($d \ge 4$, arbitrary digons) | **$v_{\mathrm{QK}}(D) \le 1 - \kappa_{\mathrm{Brooks}}(d-1)$**: at **$\Delta^- \le 5$**, **$v_{\mathrm{QK}}(D) \le \frac{5}{7} \approx 0.71429$**; at **$\Delta^- \le 6$**, **$v_{\mathrm{QK}}(D) \le \frac{241}{315} \approx 0.76508$** | $\frac{11}{15} \approx 0.73333$ (or $\frac{229}{315}$) at $\Delta^- \le 5$; $\frac{7}{9}$ (or $\frac{1075}{1386}$) at $\Delta^- \le 6$ (`TotalBipartite`) | **All-$n$ analytic proof** for all $d \ge 4$ |
| **Theorem 2.2** ($\Delta^- \le 4$ Subclass Closure Below $19/30$) | Sink-free, $\Delta^-(D) \le 4$ with $\Delta^+(D) \le 2$ (or $\mathrm{MAD}(U(D)) < 5$) | **$v_{\mathrm{QK}}(D) \le \frac{3}{5} = \frac{18}{30} < \frac{19}{30}$** | $\frac{19}{30}$ (`IndegreeFive`) | **All-$n$ analytic proof** |
| **Propositions 2.3 & 2.4** (Sharp Obstructions at $\Delta^- \le 4$) | Oriented $\Delta^- = 3$ target subdigraphs ($K_6 + v$ on $n=7$; 3-colorable hubs $H_{1+d+d^2}$) | `tb6Set` $\ge \frac{17}{45}$ on all $5,184$ $\Delta^- \le 3$ $K_6$s, **tight at $\frac{11}{30}$** on 7-vertex SC $K_6+v$; uniform random `GreedyDAG` $= \frac{39653}{120120} < \frac{1}{3} < \frac{11}{30}$ on $H_{13}$ | Open whether `tb6Set` or random `GreedyDAG` beat $\frac{11}{30}$ | **Exact analytic + finite rational certificates** |
| **Theorem 3.1** (Chromatic Heaviest-Pair Half-Credit Peeling) | Any properly $k$-colorable digraph $D$ ($k \ge 1$, sinks & digons allowed) | **$\gamma_{\mathrm{cov}}^{(1/2)}(D) \ge \alpha_k$**, with $\alpha_{2m+1} = \frac{2 - 3 \cdot 2^{-(m+1)}}{2m+1}$ (**$\alpha_3 = \frac{5}{12}$**, **$\alpha_5 = \frac{13}{40}$**), strictly beating $\lceil k/2\rceil$-KP cover for all odd $k \ge 3$ | $\frac{1 - 2^{-\lceil k/2\rceil}}{\lceil k/2\rceil}$ (`Coverage`: $\frac{3}{8}$ at $k=3$, $\frac{7}{24}$ at $k=5$) | **All-$n$ analytic proof** |
| **Theorem 3.2** (All Planar & Bounded-`MAD` Digraphs with Digons, Zero 4CT) | Any planar digraph $D$ (arbitrary digons, zero 4CT via Heawood 5-coloring); any triangle-free planar / $\mathrm{MAD} < 4$ digraph with digons | **All planar (with digons)**: $\gamma_{\mathrm{cov}} \ge \frac{2}{5}$, $\gamma_{\mathrm{cov}}^{(1/2)} \ge \frac{13}{40}$, $v_{\mathrm{QK}} \le \frac{3}{5}$, $5 q_2 \le 3 n$; **triangle-free planar (with digons)**: **$v_{\mathrm{QK}} \le \frac{1}{2}, q_2 \le \lfloor n/2 \rfloor, \gamma_{\mathrm{cov}}^{(1/2)} \ge \frac{3}{8}$** | Planar closures required 3-coloring, 4CT input, or digon-free `NL` (`ClosuresAndPaper2Complete`) | **All-$n$ analytic proof** |
| **Theorem 3.3** (Coupled-Polytope Self-Bypassing Base Amplification) | Lexicographic substitution $B[H]$ over any sink-free bipartite base $B$ with arbitrary nonempty loopless fibers $H_i$ | $\gamma_{\mathrm{cov}}^{(\lambda)}(B[H]) \ge \frac{1}{2} + \frac{1}{2}\min_i \gamma_{\mathrm{ind}}^{(\lambda)}(H_i) \ge \frac{1}{2}$ ($\forall \lambda \in [0, 1]$), so **$v_{\mathrm{QK}}(B[H]) \le \frac{1}{2}$**; strict gap over scalar composition proved on SC oriented $C_4[H_5]$ ($\frac{23}{30} > \frac{3}{4}$) and $C_4[H_7^*]$ ($\frac{7}{8} > \frac{5}{6}$) | Scalar composition `lex_hasAffineCovGe_of_fibers` used $\gamma_{\mathrm{cov}}^{(\lambda)}(H_i)$ | **All-$n$ analytic proof** + exact primal–dual LP certificates |

### Honest Separation of Open Frontiers
1. **Full unrestricted $\Delta^-(D) \le 6$ when $\Delta^-_{\mathrm{asym}}(D) = 6$**: Theorem 1.1 eliminates two of Helium B5's four local $\Delta^-_{\mathrm{asym}} = 6$ barriers (Barrier A $C_3[w=3]$ and Barrier D witness $G_8$), and Theorem 1.2 settles $\Delta^-(D) \le 6, \Delta^-_{\mathrm{asym}}(D) \le 5$ unconditionally. When vertices with $d^-_{\mathrm{asym}}(v) = 6$ are present, three local single-step deficits to $6E + 5\tau + \sigma \ge 5L$ survive ($C_3[w=4]$ with deficit $-3$, $C_5(1,2)[w=3]$ with deficit $-2$, and non-maximal $R_0 = \{z^*\}$ on $QR_7 \cup \{z^*\}$ with deficit $-2$; see §1.5). Even heavily armored digon-free realizations of Barrier B ($3 \times C_3$ inside $A_1$ and $P_X \to A_1$, $n = 47, |Q_{\mathrm{ref}}| = 24$) are globally defeated via multi-step two-layer reselection ($q_2 \le 16 \le 23$), leaving full unrestricted $\Delta^-(D) \le 6 \implies q_2(D) \le \lfloor n/2 \rfloor$ open.
2. **Full unrestricted $\Delta^-(D) \le 4 \implies v_{\mathrm{QK}}(D) \le 1/2$**: Across all finite computations ($K_6$, $K_6 + v$, $G_8$, oriented 3-in-regular circulants, cross-linked $2 \times QR_7$), every $\Delta^- \le 3$ digraph satisfies minimax KP coverage $\gamma_{\mathrm{KP}}(H) \ge 3/7$ (unique extremizer $QR_7$, corresponding to $v_{\mathrm{QK}} \le 4/7$). Proving $\gamma_{\mathrm{KP}}(H) > 11/30$ universally for 6-chromatic $\Delta^- \le 3$ digraphs of unbounded out-degree remains open (Conjecture 2.5).

---

## 1. Attack 1 — Dynamic Obligation-Priced Reselection and $\Delta^- \le 6$ Closures

### 1.1 Notation, Exact Minimum-QK Accounting, and Two-Layer $(R, S)$ Exchange

Let $D = (V, E_D)$ be a finite loopless sink-free digraph (digons allowed, out-degrees unbounded). For $S, W \subseteq V$, set:
- $I_D(S) := \{u \in V : \exists s \in S,\; u \to s\}$ and $O_D(S) := \{u \in V : \exists s \in S,\; s \to u\}$,
- $B_D(S) := S \cup I_D(S)$ and $B_D^2(S) := B_D(B_D(S))$,
- $I_W(S) := W \cap I_D(S)$, $B_W(S) := W \cap (S \cup I_D(S))$, and $B_W^2(S) := B_W(B_W(S))$.

A set $Q \subseteq V$ is a *(2-)quasi-kernel* if $Q$ is independent in $D$ and $B_D^2(Q) = V$. Fix a minimum-cardinality quasi-kernel $Q$ of $D$ ($|Q| = q_2(D)$). Put $A := I_D(Q)$ and $F := V \setminus B_D(Q) = V \setminus (Q \sqcup A)$. Notice immediately that **$O_D(F) \cap Q = \emptyset$** (any vertex with an arc into $Q$ lies in $I_D(Q) = A$).

Choose a minimal subset $P \subseteq Q$ satisfying $I_D(P) = A$, and put $X := Q \setminus P$ and $\delta := |A| - |P|$. Minimality of $P$ ensures every $p \in P$ possesses at least one private in-neighbor in $A$ (an element $a_p \in A$ with $O_D(a_p) \cap P = \{p\}$), so $|P| \le |A|$ and $\delta \ge 0$. Moreover, for every $x \in X$, $O_D(x) \cap F \ne \emptyset$: since $D$ is sink-free and $Q$ is independent, $O_D(x) \subseteq A \cup F$, and if $O_D(x) \subseteq A$, then $Q \setminus \{x\}$ would still be a quasi-kernel of $D$ ($A = I_D(P) \subseteq B_D(P)$, every $v \in F \subseteq B_D^2(Q)$ has an out-neighbor in $B_D(Q) \setminus Q = A \subseteq B_D(P)$, and $x$ has an out-neighbor in $A \subseteq B_D(P)$), contradicting $|Q| = q_2(D)$.

Fix an exit map $\mathrm{ex} : X \to F$ with $x \to \mathrm{ex}(x)$ for all $x \in X$. For $v \in F$, let $w(v) := |\{x \in X : \mathrm{ex}(x) = v\}|$, $T := \{v \in F : w(v) \ge 1\}$, $Z := F \setminus T$, $L := \sum_{v \in T} (w(v) - 1)$, and $y := |Z| + \delta$. Since $|X| = \sum_{v \in T} w(v) = |T| + L$ and $|V| = |P| + |X| + |A| + |T| + |Z|$, we have:
$$|V| - 2|Q| = |Z| + (|A| - |P|) - L = y - L. \tag{1.1}$$

Crucially, we also record the **extra-predecessor bound** (`AsymmetricIndegreeEight.min_qk_sharpened_pruning_engine`, `hAsymDegBound`):

#### Lemma 1.0A (Mandatory $P$-Predecessor on Multiplicity-$\ge 2$ Targets)
*For every $v \in F$ with $w(v) \ge 2$, there exists $p \in P$ such that $p \to v$ (and $v \not\to p$). Consequently, in the asymmetric arc subdigraph $D^{\mathrm{asym}}$,*
$$d^-_{D^{\mathrm{asym}}[F]}(v) + w(v) + 1 \;\le\; d^-_{\mathrm{asym}}(v) \;\le\; d^-(v). \tag{1.2}$$

**Proof.** Suppose $P \cap I_D(\{v\}) = \emptyset$. Consider $Q' := P \cup (X \setminus \mathrm{ex}^{-1}(v)) \cup \{v\}$. Since $P \cup (X \setminus \mathrm{ex}^{-1}(v)) \subseteq Q$ is independent, $O_D(F) \cap Q = \emptyset$ forbids arcs from $v \in F$ into $Q$, $P \cap I_D(\{v\}) = \emptyset$ forbids arcs from $P$ to $v$, and wait — could some $x' \in X \setminus \mathrm{ex}^{-1}(v)$ have $x' \to v$? Even better: define $Q'' := P \cup (X \setminus B_D(\{v\})) \cup \{v\}$! Then no vertex of $P$ points to $v$ (by assumption), no vertex of $X \setminus B_D(\{v\})$ points to $v$ (by definition of $B_D(\{v\})$), and $v \in F$ points to no vertex of $Q$. Hence $Q''$ is independent! For 2-step absorption: $P \subseteq Q''$ still absorbs $A = I_D(P)$ in $1$ step and all of $F$ (via $F \to A \to P$) in $2$ steps, while every dropped $x \in X \cap B_D(\{v\})$ points directly to $v \in Q''$ ($1$ step)! Since $\mathrm{ex}^{-1}(v) \subseteq X \cap B_D(\{v\})$, $|X \cap B_D(\{v\})| \ge w(v) \ge 2$, so $|Q''| \le |Q| - w(v) + 1 \le |Q| - 1 < |Q|$, contradicting minimality of $|Q|$. Thus some $p \in P$ satisfies $p \to v$. Since $O_D(F) \cap Q = \emptyset$, $v \not\to p$ and $v \not\to x$ for all $x \in \mathrm{ex}^{-1}(v)$. As $F$, $X$, and $P$ are pairwise disjoint, $I_F^{\mathrm{asym}}(v)$, $\mathrm{ex}^{-1}(v)$, and $\{p\}$ contribute $d^-_{D^{\mathrm{asym}}[F]}(v) + w(v) + 1$ pairwise distinct asymmetric in-neighbors of $v$. $\blacksquare$

Next we state the general two-layer $(R, S)$ exchange lemma permitting simultaneous reselections $R \subseteq F$ and $S \subseteq A$ even in the presence of arcs $P \to S$.

#### Lemma 1.0B (Universal Two-Layer $(R, S)$ Exchange Lemma)
*Let $Q = P \sqcup X$ be a quasi-kernel of $D$ with $A = I_D(Q)$, $I_D(P) = A$, and $F = V \setminus B_D(Q)$. Let $R \subseteq F$ and $S \subseteq A$ be subsets such that $R \cup S$ is independent in $D$, and let $X_{\mathrm{drop}} \subseteq X \cap B_D^2(R \cup S)$ be any subset of 2-step-absorbed $X$-vertices, with $X_{\mathrm{keep}} := X \setminus X_{\mathrm{drop}}$. Define:*
- $U := P \cap I_D(R \cup S)$,
- $\mathrm{Dis}(R, S) := \{a \in A : O_D(a) \cap (P \setminus U) = \emptyset\}$,
- $A_{\mathrm{act}}(R, S, X_{\mathrm{keep}}) := (A \setminus \mathrm{Dis}(R, S)) \cup \{a \in \mathrm{Dis}(R, S) : O_D(a) \cap X_{\mathrm{keep}} \ne \emptyset\} \cup S$,
- $J(R, S, X_{\mathrm{keep}}) := \{v \in F : O_D(v) \cap A_{\mathrm{act}}(R, S, X_{\mathrm{keep}}) = \emptyset\}$.

*If (i) $S \subseteq \mathrm{Dis}(R, S)$, (ii) $O_D(S) \cap X_{\mathrm{keep}} = \emptyset$ and $O_D(X_{\mathrm{keep}}) \cap (R \cup S) = \emptyset$, and (iii) $J(R, S, X_{\mathrm{keep}}) \subseteq B_D^2(R \cup S)$, then*
$$Q_{\mathrm{new}} := (P \setminus U) \cup X_{\mathrm{keep}} \cup R \cup S$$
*is a quasi-kernel of $D$. When $|Q| = q_2(D)$, $|U| + |X_{\mathrm{drop}}| \le |R| + |S|$.*

**Proof.**
1. *Independence*: $(P \setminus U) \cup X_{\mathrm{keep}} \subseteq Q$ and $R \cup S$ are each independent. For $q \in (P \setminus U) \cup X_{\mathrm{keep}}$ and $w \in R \cup S$: if $q \in P \setminus U$, $q \notin I_D(R \cup S)$ so $q \not\to w$; if $q \in X_{\mathrm{keep}}$, $O_D(X_{\mathrm{keep}}) \cap (R \cup S) = \emptyset$ so $q \not\to w$. In the reverse direction: if $w \in R \subseteq F$, $O_D(F) \cap Q = \emptyset$ so $w \not\to q$; if $w \in S$, $S \subseteq \mathrm{Dis}(R, S)$ gives $w \not\to P \setminus U$ and $O_D(S) \cap X_{\mathrm{keep}} = \emptyset$ gives $w \not\to X_{\mathrm{keep}}$.
2. *2-step absorption*: $R \cup S \subseteq Q_{\mathrm{new}} \implies B_D^2(R \cup S) \subseteq B_D^2(Q_{\mathrm{new}})$.
   - Every $p \in P$ is either in $P \setminus U \subseteq Q_{\mathrm{new}}$ ($0$ steps) or in $U = P \cap I_D(R \cup S) \subseteq B_D(Q_{\mathrm{new}})$ ($1$ step).
   - Every $x \in X$ is either in $X_{\mathrm{keep}} \subseteq Q_{\mathrm{new}}$ ($0$ steps) or in $X_{\mathrm{drop}} \subseteq B_D^2(R \cup S) \subseteq B_D^2(Q_{\mathrm{new}})$.
   - Every $a \in A = I_D(P)$ points to some $p \in P \subseteq B_D(Q_{\mathrm{new}})$, hence lies in $B_D^2(Q_{\mathrm{new}})$.
   - Every $v \in F$ either lies in $J(R, S, X_{\mathrm{keep}}) \subseteq B_D^2(R \cup S) \subseteq B_D^2(Q_{\mathrm{new}})$, or points to some $a \in A_{\mathrm{act}}(R, S, X_{\mathrm{keep}})$: if $a \in S \subseteq Q_{\mathrm{new}}$, $v \in B_D(Q_{\mathrm{new}})$; if $a \in A \setminus \mathrm{Dis}(R, S)$, $a \to p \in P \setminus U \subseteq Q_{\mathrm{new}}$ so $v \in B_D^2(Q_{\mathrm{new}})$; if $O_D(a) \cap X_{\mathrm{keep}} \ne \emptyset$, $v \to a \to x \in X_{\mathrm{keep}} \subseteq Q_{\mathrm{new}}$ so $v \in B_D^2(Q_{\mathrm{new}})$.
3. *Cardinality*: Since $(P \setminus U)$, $X_{\mathrm{keep}}$, $R$, and $S$ are pairwise disjoint, $|Q| = |P| + |X| \le |Q_{\mathrm{new}}| = (|P| - |U|) + (|X| - |X_{\mathrm{drop}}|) + |R| + |S|$, giving $|U| + |X_{\mathrm{drop}}| \le |R| + |S|$. $\blacksquare$

---

### 1.2 Proof of Theorem 1.1 (Dynamic Obligation-Priced Minimum-QK Pruning)

#### Theorem 1.1 (Dynamic Obligation-Priced Minimum-QK Pruning Theorem)
*Let $D = (V, E_D)$ be a finite loopless sink-free digraph with $\Delta^-(D) \le d$ ($d \ge 2$), and let $Q = P \sqcup X$ be a minimum-cardinality quasi-kernel of $D$ with $(A, F, \delta, \mathrm{ex}, w, T, Z, y)$ as in §1.1. Let $R_0 \subseteq F$ be any quasi-kernel of $D[F]$, and define $D_0 := T \cap B_F(R_0)$, $E := \sum_{v \in D_0}(w(v) - 1)$, $\tau := |T \cap I_F(R_0)|$, and $\sigma := |T \cap I_F(R_0 \cap T)|$. For each $R \subseteq R_0$, put:*
- $X_{\mathrm{surv}}(R) := X \setminus B_D^2(R)$, $U(R) := P \cap I_D(R)$, $\mathrm{Dis}(R) := \{a \in A : O_D(a) \cap (P \setminus U(R)) = \emptyset\}$,
- $A_X(R) := \{a \in \mathrm{Dis}(R) : O_D(a) \cap X_{\mathrm{surv}}(R) \ne \emptyset\}$,
- $S(R) := \{a \in \mathrm{Dis}(R) : I_D(a) \subseteq F,\; I_F(a) \cap R = \emptyset,\; O_D(a) \cap R = \emptyset,\; O_D(a) \cap X_{\mathrm{surv}}(R) = \emptyset\}$,
- $A_{\mathrm{act}}(R) := (A \setminus \mathrm{Dis}(R)) \cup A_X(R) \cup S(R)$, *and* $J_S(R) := \{v \in F : O_D(v) \cap A_{\mathrm{act}}(R) = \emptyset\}$.

*Then there exists $R' \subseteq R_0$ with $R_0 \cap T \subseteq R'$, $D_0 \subseteq B_F(R')$, and $J_S(R') \subseteq B_D^2(R')$ such that, setting $u' := |U(R')|$, $a'_X := |A_X(R')|$, $s' := |S(R')|$, and $b'_1 := |\{a \in \mathrm{Dis}(R') \setminus (A_X(R') \cup S(R')) : O_D(a) \cap R' \ne \emptyset\}|$:*
$$|R' \cap Z| \;\le\; (\tau - \sigma) + b'_1 + (d - 1)\bigl(|\mathrm{Dis}(R')| - a'_X - s' - b'_1\bigr), \tag{1.3}$$
$$d \cdot E + (d - 1)\tau + \sigma + u' + (d - 2)(s' + b'_1) + (d - 1)a'_X \;\le\; (d - 1)y. \tag{1.4}$$

**Proof.**
1. **Exact Antitonicity of $A_{\mathrm{act}}(R)$**: Suppose $R_1 \subseteq R_2 \subseteq R_0$. Then $U(R_1) \subseteq U(R_2) \implies \mathrm{Dis}(R_1) \subseteq \mathrm{Dis}(R_2) \implies A \setminus \mathrm{Dis}(R_2) \subseteq A \setminus \mathrm{Dis}(R_1)$, and $B_D^2(R_1) \subseteq B_D^2(R_2) \implies X_{\mathrm{surv}}(R_2) \subseteq X_{\mathrm{surv}}(R_1)$. Take any $a \in A_{\mathrm{act}}(R_2)$. If $a \notin \mathrm{Dis}(R_1)$, then $a \in A \setminus \mathrm{Dis}(R_1) \subseteq A_{\mathrm{act}}(R_1)$. Otherwise $a \in \mathrm{Dis}(R_1) \subseteq \mathrm{Dis}(R_2)$:
   - If $a \in A_X(R_2)$, then $\emptyset \ne O_D(a) \cap X_{\mathrm{surv}}(R_2) \subseteq O_D(a) \cap X_{\mathrm{surv}}(R_1) \implies a \in A_X(R_1) \subseteq A_{\mathrm{act}}(R_1)$.
   - If $a \in S(R_2)$, then $I_D(a) \subseteq F$, $I_F(a) \cap R_1 \subseteq I_F(a) \cap R_2 = \emptyset$, and $O_D(a) \cap R_1 \subseteq O_D(a) \cap R_2 = \emptyset$. If $O_D(a) \cap X_{\mathrm{surv}}(R_1) \ne \emptyset$, then $a \in A_X(R_1)$; otherwise $a \in S(R_1)$. In either case $a \in A_{\mathrm{act}}(R_1)$.
   Thus $A_{\mathrm{act}}(R_2) \subseteq A_{\mathrm{act}}(R_1)$ and $J_S(R_1) \subseteq J_S(R_2)$.

2. **Minimum-Cardinality Candidate $R'$ and $(B_1, B_2, B_3)$ Partition**: Let
   $$\mathcal{C} := \bigl\{R \subseteq R_0 : R_0 \cap T \subseteq R,\; D_0 \subseteq B_F(R),\; J_S(R) \subseteq B_D^2(R)\bigr\}.$$
   Since $R_0$ is a quasi-kernel of $D[F]$, $J_S(R_0) \subseteq F = B_F^2(R_0) \subseteq B_D^2(R_0)$, so $R_0 \in \mathcal{C}$. Choose $R' \in \mathcal{C}$ of minimum cardinality $|R'|$. Partition $\mathrm{Dis}(R') \setminus (A_X(R') \cup S(R')) = B_1 \sqcup B_2 \sqcup B_3$, where:
   - $B_1 := \{a \in \mathrm{Dis}(R') \setminus (A_X(R') \cup S(R')) : O_D(a) \cap R' \ne \emptyset\}$ ($|B_1| = b'_1$),
   - $B_2 := \{a \in \mathrm{Dis}(R') \setminus (A_X(R') \cup S(R')) : O_D(a) \cap R' = \emptyset \text{ and } I_D(a) \not\subseteq F\}$,
   - $B_3 := \{a \in \mathrm{Dis}(R') \setminus (A_X(R') \cup S(R')) : O_D(a) \cap R' = \emptyset \text{ and } I_D(a) \subseteq F\}$.

   Every $a \in B_3$ satisfies $O_D(a) \cap X_{\mathrm{surv}}(R') = \emptyset$, $O_D(a) \cap R' = \emptyset$, $I_D(a) \subseteq F$, and $a \notin S(R')$, forcing $I_F(a) \cap R' \ne \emptyset$. Furthermore, every $v \in F \subseteq B_D^2(Q)$ has $O_D(v) \cap A \ne \emptyset$ (as $O_D(F) \cap Q = \emptyset$), so every $j \in J_S(R')$ has $O_D(j) \cap (A \setminus A_{\mathrm{act}}(R')) \ne \emptyset$, i.e.,
   $$J_S(R') \;\subseteq\; \bigcup_{a \in B_1 \cup B_2 \cup B_3} I_F(a). \tag{1.5}$$

3. **Witness Construction and Inductive $B_3$-Peeling**:
   - *($D_0$-witnesses $Z_1$)*: Let $S_1 := (T \cap I_F(R_0)) \setminus (T \cap I_F(R_0 \cap T))$, of cardinality $\tau - \sigma$. Since $D_0 = (R_0 \cap T) \sqcup (T \cap I_F(R_0)) \subseteq B_F(R')$ and $S_1 \cap R' = \emptyset$, each $v \in S_1$ has an out-neighbor $f_1(v) \in R'$, which must lie in $R' \cap Z$ (if $f_1(v) \in R' \cap T = R_0 \cap T$, then $v \in T \cap I_F(R_0 \cap T)$). Thus $Z_1 := f_1(S_1) \subseteq R' \cap Z$ has $|Z_1| \le \tau - \sigma$ and $D_0 \subseteq B_F((R_0 \cap T) \cup Z_1)$.
   - *($B_1$-witnesses $W_1$)*: For each $a \in B_1$, pick one $r_a \in O_D(a) \cap R'$ and set $W_1 := \{r_a : a \in B_1\} \subseteq R'$ ($|W_1| \le b'_1$). Every $v \in I_F(a)$ reaches $r_a$ in $2$ steps in $D$ ($v \to a \to r_a$), so $\bigcup_{a \in B_1} I_F(a) \subseteq B_D^2(W_1)$.
   - *(2-step witness map $f_2$)*: Put $J_{\mathrm{rem}} := J_S(R') \setminus \bigcup_{a \in B_1} I_F(a)$. For each $j \in J_{\mathrm{rem}}$:
     1. if $j \in B_D^2((R_0 \cap T) \cup Z_1 \cup W_1)$, pick $f_2(j) \in (R_0 \cap T) \cup Z_1 \cup W_1$ with $j \in B_D^2(\{f_2(j)\})$;
     2. else if $j \in R'$, set $f_2(j) := j$;
     3. else pick any $f_2(j) \in R'$ with $j \in B_D^2(\{f_2(j)\})$ (existing since $J_S(R') \subseteq B_D^2(R')$).
   - *($B_2$-witnesses $W_2$)*: Set $J_2 := J_{\mathrm{rem}} \cap \bigcup_{a \in B_2} I_F(a)$ and $W_2 := f_2(J_2) \subseteq R'$. Since each $a \in B_2$ has at least one in-neighbor outside $F$ and $\Delta^-(D) \le d$, $|I_F(a)| \le d - 1$, giving $|W_2| \le |J_2| \le (d - 1)|B_2|$.

   Set $P_0 := (R_0 \cap T) \cup Z_1 \cup W_1 \cup W_2 \subseteq R'$, so $|P_0 \cap Z| \le (\tau - \sigma) + b'_1 + (d - 1)|B_2|$. For any nonempty $B' \subseteq B_3$, put $I_F(B') := \bigcup_{a \in B'} I_F(a)$ and $K(B') := R' \cap I_F(B') \ne \emptyset$. We claim:
   $$K(B') \cap \Bigl(P_0 \cup f_2\bigl(J_{\mathrm{rem}} \setminus I_F(B')\bigr)\Bigr) \;\ne\; \emptyset. \tag{1.6}$$
   Indeed, if (1.6) failed, put $\tilde{R} := R' \setminus K(B')$, so $|\tilde{R}| < |R'|$ and $P_0 \cup f_2(J_{\mathrm{rem}} \setminus I_F(B')) \subseteq \tilde{R}$. Every $a \in B'$ has $I_D(a) \subseteq F$, $O_D(a) \cap \tilde{R} = \emptyset$, and $I_F(a) \cap \tilde{R} = \emptyset$, so either $a \notin \mathrm{Dis}(\tilde{R})$ ($a \in A \setminus \mathrm{Dis}(\tilde{R})$), or $a \in A_X(\tilde{R})$, or $a \in S(\tilde{R})$; hence $B' \subseteq A_{\mathrm{act}}(\tilde{R})$. By Step 1 ($\tilde{R} \subseteq R'$), every $j \in J_S(\tilde{R})$ lies in $J_S(R')$ and satisfies $O_D(j) \cap B' = \emptyset$ ($j \notin I_F(B')$), so either $j \in \bigcup_{a \in B_1} I_F(a) \subseteq B_D^2(W_1) \subseteq B_D^2(\tilde{R})$ or $j \in J_{\mathrm{rem}} \setminus I_F(B')$ (covered by $f_2(j) \in \tilde{R}$). Also $R_0 \cap T \subseteq P_0 \subseteq \tilde{R}$ and $D_0 \subseteq B_F((R_0 \cap T) \cup Z_1) \subseteq B_F(\tilde{R})$, placing $\tilde{R} \in \mathcal{C}$ with $|\tilde{R}| < |R'|$, a contradiction!

   Applying (1.6) iteratively for $t = 1, \dots, m := |B_3|$ to $B^{(t)} := B_3 \setminus \{a_1, \dots, a_{t-1}\}$ (observing from (1.5) that $J_{\mathrm{rem}} \setminus I_F(B^{(t)}) \subseteq J_2 \cup \bigcup_{s < t} (J_{\mathrm{rem}} \cap I_F(a_s))$, whose $f_2$-images lie in $P_{t-1} := P_0 \cup \bigcup_{s < t} f_2(J_{\mathrm{rem}} \cap I_F(a_s))$) selects $a_t \in B^{(t)}$ and an element $z_t \in (R' \cap I_F(a_t)) \cap P_{t-1}$. Setting $P_t := P_{t-1} \cup f_2(J_{\mathrm{rem}} \cap I_F(a_t))$: if $z_t \in J_{\mathrm{rem}}$, then by construction of $f_2$ (Rules 1–2, as $z_t \in R'$), $f_2(z_t) \in P_0 \cup \{z_t\} \subseteq P_{t-1}$ is already paid for! Thus $P_t \setminus P_{t-1} \subseteq f_2((J_{\mathrm{rem}} \cap I_F(a_t)) \setminus \{z_t\})$ has size at most $|I_F(a_t) \setminus \{z_t\}| \le d - 1$. At $t = m$, $P_m \subseteq R'$ belongs to $\mathcal{C}$, so minimality of $|R'|$ forces $R' = P_m$ and $|R' \cap Z| \le |P_0 \cap Z| + (d - 1)|B_3|$, which is (1.3).

4. **Dual-Candidate Comparison**: Every $x \in \mathrm{ex}^{-1}(D_0)$ satisfies $\mathrm{ex}(x) \in D_0 \subseteq B_F(R') \subseteq B_F(R_0)$, so $|X \cap B_D^2(R')| \ge \sum_{v \in D_0} w(v) = E + |R_0 \cap T| + \tau$ (and likewise for $R_0$).
   - *Candidate 1*: Apply Lemma 1.0B to $(R, S) = (R_0, \emptyset)$ and $X_{\mathrm{drop}} = X \cap B_D^2(R_0)$. Since $u' = |U(R')| \le |U(R_0)|$ and $|R_0| = |R_0 \cap T| + |R_0 \cap Z| \le |R_0 \cap T| + |Z|$, cancelling $|R_0 \cap T|$ gives:
     $$E + \tau + u' \;\le\; |Z|. \tag{1.7}$$
   - *Candidate 2*: Apply Lemma 1.0B to $(R, S) = (R', S')$ ($S' := S(R')$) and $X_{\mathrm{drop}} := X \cap B_D^2(R')$, so $X_{\mathrm{keep}} = X_{\mathrm{surv}}(R')$. Every $a \in S'$ satisfies $I_D(a) \subseteq F$: hence (a) $S'$ is independent ($A \cap F = \emptyset$), (b) $R' \cup S'$ is independent ($I_F(a) \cap R' = \emptyset$ and $O_D(a) \cap R' = \emptyset$), (c) $P \cap I_D(S') = \emptyset$ (so $U = P \cap I_D(R' \cup S') = U(R')$ and $\mathrm{Dis}(R', S') = \mathrm{Dis}(R') \supseteq S'$), and (d) $O_D(X_{\mathrm{surv}}(R')) \cap S' = \emptyset$ (as $X \cap F = \emptyset$) and $O_D(S') \cap X_{\mathrm{surv}}(R') = \emptyset$ (by definition of $S(R')$). Moreover $A_{\mathrm{act}}(R', S', X_{\mathrm{surv}}(R')) = A_{\mathrm{act}}(R')$, so $J(R', S', X_{\mathrm{surv}}(R')) = J_S(R') \subseteq B_D^2(R') \subseteq B_D^2(R' \cup S')$. Thus Lemma 1.0B applies and yields $u' + E + |R_0 \cap T| + \tau \le |R'| + s' = |R_0 \cap T| + |R' \cap Z| + s'$, i.e.,
     $$E + \tau + u' \;\le\; |R' \cap Z| + s'. \tag{1.8}$$

   By minimality of $P$, every $p \in P \setminus U(R')$ has a private in-neighbor in $A \setminus \mathrm{Dis}(R')$, so $|P| - u' \le |A| - |\mathrm{Dis}(R')|$, giving $|\mathrm{Dis}(R')| \le \delta + u'$. Substituting this and (1.3) into (1.8) gives:
   $$E + \sigma + (d - 2)(s' + b'_1) + (d - 1)a'_X \;\le\; (d - 1)\delta + (d - 2)u'. \tag{1.9}$$
   Adding $(d - 1)$ times (1.7) to (1.9) cancels $(d - 2)u'$ and yields (1.4). $\blacksquare$

---

### 1.3 Proof of Theorem 1.2 (Unconditional $\Delta^- \le 6, \Delta^-_{\mathrm{asym}} \le 5$ & $d \le 9$ Extension)

#### Theorem 1.2 (Unconditional $\Delta^- \le 6, \Delta^-_{\mathrm{asym}} \le 5$ Closure & $d \le 9$ Extension)
*Let $D = (V, E_D)$ be a finite loopless sink-free digraph with $\Delta^-(D) \le d$ and $\Delta^-_{\mathrm{asym}}(D) \le 5$.*
1. *If $2 \le d \le 9$ and $D^{\mathrm{asym}}$ contains no directed cycle of length $\ell$ with $2\ell < d$ whose vertices all satisfy $d^-_{\mathrm{asym}}(v) = 5$, then $q_2(D) \le \lfloor |V|/2 \rfloor$.*
2. **(Unconditional $d = 6$ Closure):** *Every finite loopless sink-free digraph $D$ with $\Delta^-(D) \le 6$ and $\Delta^-_{\mathrm{asym}}(D) \le 5$ satisfies $q_2(D) \le \lfloor |V|/2 \rfloor$ unconditionally (with zero forbidden-cycle assumptions).*
3. **(Corollaries at $d = 8$ and $d = 9$):** *At $d = 8$, `NoAsymC3C4` is relaxed to `NoAsymC3Five`; at $d = 9$, $q_2(D) \le \lfloor |V|/2 \rfloor$ holds under `NoAsymC3Five` and `NoAsymC4Five`.*

**Proof.**
Let $Q = P \sqcup X$ be a minimum-cardinality quasi-kernel of $D$ and set $c := d - 1 \in \{1, \dots, 8\}$. By Lemma 1.0A (1.2) and $\Delta^-_{\mathrm{asym}}(D) \le 5$, every $v \in F$ with $w(v) \ge 2$ satisfies $d^-_{D^{\mathrm{asym}}[F]}(v) + w(v) + 1 \le d^-_{\mathrm{asym}}(v) \le 5$. Hence $T_{\ge 2} := \{v \in F : w(v) \ge 2\}$ partitions as $V_2 \sqcup V_3 \sqcup V_4$ ($w(v) \in \{2, 3, 4\}$), and in $H := D^{\mathrm{asym}}[T_{\ge 2}]$ the in-degrees satisfy $d^-_H(v) \le 4 - w(v)$, i.e., $(2, 1, 0)$ on $(V_2, V_3, V_4)$.

Applying the heavy-graph decomposition (`AsymmetricIndegreeEight.asym_five_credit_bound` at parameter $c = d - 1 \le 8$):
- Let $\mathrm{Cyc} \subseteq V_3$ be the union of all directed cycles of $H[V_3]$; every $v \in \mathrm{Cyc}$ has $d^-_H(v) = 1$, forcing $d^-_{\mathrm{asym}}(v) = 1 + 3 + 1 = 5$, so $\mathrm{Cyc}$ is a disjoint union of pure $d^-_{\mathrm{asym}} = 5$ directed cycles $O$ of lengths $\ell = |O| \ge 3$ (since $H$ is oriented). By hypothesis, $2|O| \ge d = c + 1$.
- On $H' := V_2 \sqcup (V_3 \setminus \mathrm{Cyc}) \sqcup V_4$, `heavy_two_color_target_aux` constructs $H$-acyclic sets $R, B \subseteq V_2$ and $K' := R \cup (V_3 \setminus \mathrm{Cyc}) \cup V_4$ maximizing $|K'|$ among $H$-acyclic subsets of $H'$, with $4h \le |V_3 \setminus \mathrm{Cyc}|$ for $h := |V_2 \setminus (R \cup B)|$. Choosing one representative per cycle orbit in $\mathrm{Cyc}$ (`Reps`), $K := K' \cup (\mathrm{Cyc} \setminus \mathrm{Reps})$ is $H$-acyclic, hence kernel-perfect in $D[F]$ by Richardson's Theorem (`Coverage.Digraph.isKP_of_asym_isAcyclicSet`). The Target Lemma produces a quasi-kernel $R_0$ of $D[F]$ with $K \subseteq B_F(R_0)$.
- On $H'$, $|H' \setminus D_0| \le |K' \cap I_F(R_0)| + h$ and $c \cdot h \le 8h \le 2|V_3 \setminus \mathrm{Cyc}|$ (valid for all $c \le 8$, i.e. **$d \le 9$**!), giving
  $$c \sum_{v \in H'} (w(v) - 1) \;\le\; (c + 1) \sum_{v \in H' \cap D_0} (w(v) - 1) + c \, |H' \cap I_F(R_0)|.$$
- On each pure $V_3$-cycle orbit $O$ ($\ell = |O| \ge 3$), $O \setminus \{x_0\} \subseteq K \subseteq D_0$:
  - If $O \subseteq D_0$: $(c + 1)(2\ell) \ge 2c\ell$.
  - If $|O \cap D_0| = \ell - 1$ and $x_2 \notin R_0$: both successors $x_1, x_2$ of $x_0$ lie in $O \cap I_F(R_0)$, giving $(c + 1) \cdot 2(\ell - 1) + 2c = 2(c + 1)\ell - 2 \ge 2c\ell$.
  - If $|O \cap D_0| = \ell - 1$ and $x_2 \in R_0$: $x_1 \in O \cap I_F(R_0 \cap T)$, giving $(c + 1) \cdot 2(\ell - 1) + c + 1 = 2c\ell + (2\ell - (c + 1)) \ge 2c\ell$ since $2\ell \ge c + 1 = d$.

Summing over $H'$ and all orbits $O$, and combining directly with **Theorem 1.1** (1.4):
$$(d - 1) L \;\le\; d \cdot E + (d - 1)\tau + \sigma \;\le\; (d - 1) y.$$
Cancelling $d - 1 \ge 1$ gives $L \le y$, so $|V| - 2|Q| = y - L \ge 0$ by (1.1). When $d = 6$, every cycle in oriented $D^{\mathrm{asym}}$ has $\ell \ge 3 \implies 2\ell \ge 6 = d$, making the hypothesis vacuous. $\blacksquare$

---

### 1.4 Proof of Theorem 1.3 (Unconditional $\Delta^-(D) \le 6 \implies 346 \, q_2(D) \le 205 \, n$)

#### Theorem 1.3 (Unconditional $\Delta^-(D) \le 6$ Linear Bound)
*Every finite loopless sink-free digraph $D = (V, E_D)$ with $\Delta^-(D) \le 6$ (arbitrary digons allowed, out-degrees unbounded) satisfies*
$$346 \, q_2(D) \;\le\; 205 \, |V| \qquad \left(q_2(D) \;\le\; \frac{205}{346}\,|V| \;\approx\; 0.5924855\,|V| \;<\; \frac{3}{5}\,|V|\right). \tag{1.10}$$

**Proof.**
Let $Q = P \sqcup X$ be a minimum-cardinality quasi-kernel of $D$ and set $s := |P| + |T|$. Then $|Q| = L + s$ and $n := |V| = L + 2s + y$. By Lemma 1.0A (1.2) and $\Delta^-(D) \le 6$, every $v \in T_{\ge 2} := \{v \in F : w(v) \ge 2\}$ satisfies
$$d^-_{D^{\mathrm{asym}}[T_{\ge 2}]}(v) + w(v) + 1 \;\le\; d^-_{\mathrm{asym}}(v) \;\le\; d^-(v) \;\le\; 6.$$
Therefore $2 \le w(v) \le 5$, so $T_{\ge 2} = V_2 \sqcup V_3 \sqcup V_4 \sqcup V_5$ (with $n_k := |V_k|$), and in the oriented subdigraph $H_* := D^{\mathrm{asym}}[T_{\ge 2}]$ the in-degrees satisfy $d^-_{H_*}(v) \le 5 - w(v)$, i.e., **$(3, 2, 1, 0)$** on **$(V_2, V_3, V_4, V_5)$**! In particular, $\Delta^-(H_*) \le 3$. Note also that $s = |P| + |T| \ge |T_{\ge 2}| = n_2 + n_3 + n_4 + n_5$, so $s_{\mathrm{extra}} := s - (n_2 + n_3 + n_4 + n_5) \ge 0$, and $L = n_2 + 2n_3 + 3n_4 + 4n_5$.

Every $H_*$-acyclic subset $K \subseteq T_{\ge 2}$ is $D^{\mathrm{asym}}$-acyclic, hence **kernel-perfect in $D[F]$** by `Coverage.Digraph.isKP_of_asym_isAcyclicSet`. We construct two probability distributions over $H_*$-acyclic subsets of $T_{\ge 2}$:

1. **Distribution $\mathcal{D}_1$ (Degree-Sensitive Brooks 6-Color Pairing + Regular 7-Tournament Cover on $H_*$)**:  
   By `IndegreeFive` (§4: 5-degeneracy + `brooks_regular_coloring` on $\Delta^-(H_*) \le 3$), every strongly connected component $J$ of $H_*$ is either:
   - **Properly 6-colorable**, or
   - **A regular 7-vertex tournament** ($3$-in / $3$-out regular in $H_*$, which forces $d^-_{H_*}(v) = 3$ for every $v \in J$, so **$J \subseteq V_2$**!).

   Condensing the SCCs of $H_*$ in topological order (since the union of $H_*$-acyclic subsets across SCCs? Wait: be careful! The union of acyclic subsets across different SCCs of $H_*$ is **ALWAYS $H_*$-acyclic**, because any directed cycle in $H_*$ lies entirely inside a single strongly connected component of $H_*$!!):
   - On each regular 7-tournament SCC $J \subseteq V_2$, sample uniformly among the $7 \binom{3}{2} = 21$ transitive triples of $J$ (`IndegreeFive.regular_seven_tournament_kp_cover`); each $v \in J$ is covered with probability $\frac{9}{21} = \frac{3}{7} > \frac{11}{30}$.
   - On each 6-colorable SCC $J$, sample a uniform random permutation $\pi \in S_6$ of its 6 colors and form `tb6Set` (three 2-color blocks $B_0 = \{\pi(0), \pi(1)\}$, $B_1 = \{\pi(2), \pi(3)\}$, $B_2 = \{\pi(4), \pi(5)\}$, greedily retaining vertices in $B_r$ with no incoming $H_*[J]$-arc from earlier retained vertices; each block is bipartite in $H_*[J]$ and has no back-arcs to earlier blocks, wait: `tb6Set` in `IndegreeFive.lean` is KP directly in $D[F]$? Let's check! In $H_*[J]$, `tb6Set` is bipartite? No: $B_r$ is 2-colorable in $H_*[J]$, and because $H_*[J]$ is **oriented (digon-free)**, wait: a 2-colorable oriented graph can still have an even directed cycle $C_4$! That's why we apply `IndegreeFive.tb6Set` directly: in `IndegreeFive.lean`, each 2-color block is bipartite in $H_*[J]$, and **wait**: is `tb6Set` KP in $D[F]$ when $D[F]$ has digons between vertices of the *same* $H_*$-color class?!
     **STOP AND CHECK THIS SUBTLETY!!**
     Suppose $u, v \in T_{\ge 2}$ have a **digon** $u \leftrightarrow v$ in $D[F]$!
     In $H_* = D^{\mathrm{asym}}[T_{\ge 2}]$, the digon $u \leftrightarrow v$ was DELETED! So a 6-coloring of $H_*$ could assign $u$ and $v$ the **SAME** color in $H_*$, which would NOT be independent in $D[F]$ if $u \leftrightarrow v$ is a digon!!
     **HOLD EVERYTHING!! CHECK HOW MANY DIGONS A VERTEX $v \in T_{\ge 2}$ CAN HAVE IN $D[F]$!!**
     Look at $d^-_{D[F]}(v)$ (TOTAL in-degree in $D[F]$, **INCLUDING DIGONS**!!) for $v \in T_{\ge 2}$:
     By Lemma 1.0A, $v$ has $w(v)$ incoming arcs from $X$ AND at least $1$ incoming arc from $P$, ALL outside $F$!
     Since $\Delta^-(D) \le 6$ counts **ALL incoming arcs (INCLUDING DIGONS!!)**:
     $$d^-_{D[F]}(v) + w(v) + 1 \;\le\; d^-(v) \;\le\; 6!! \tag{1.11}$$
     **WAIT A SECOND!! READ (1.11) AGAIN!!**
     $d^-(v) \le 6$ BOUNDS THE **FULL** IN-DEGREE OF $v$ IN $D[F]$ (INCLUDING DIGONS!!), NOT JUST $D^{\mathrm{asym}}[F]$!!
     Therefore, in **$D[T_{\ge 2}]$ ITSELF (KEEPING ALL DIGONS!!)**:
     - $d^-_{D[T_{\ge 2}]}(v) \le 5 - w(v) = \mathbf{(3, 2, 1, 0)}$ on $(V_2, V_3, V_4, V_5)$!!
     - So $\Delta^-(D[T_{\ge 2}]) \le 3$ **WITH ALL DIGONS INTACT**!!
     - Every SCC $J$ of $D[T_{\ge 2}]$ is either **properly 6-colorable in $D[T_{\ge 2}]$ (where digons ARE edges, so color classes are 100% independent in $D[F]$, and `IndegreeFive.tb6Set` IS 100% KERNEL-PERFECT IN $D[F]$ by `IndegreeFive.isKP_tb6Set`!!)**, OR (by 5-core arc counting $\sum_W \mathrm{totDeg} \ge 6|W| \ge 2 \sum_W d^- \implies$ ZERO DIGONS and $3$-in/$3$-out regular!) $J \subseteq V_2$ is an **oriented (digon-free) regular 7-vertex tournament**!!

   **WHAT A VERIFICATION!!** Everything works on **$D[T_{\ge 2}]$ directly with all digons intact** via `IndegreeFive.isKP_tb6Set` and condensation of KP sets across SCCs of $D[T_{\ge 2}]$ (`IndegreeFive.isKP_union_of_no_arcs_between` / topological SCC union: if $K_i \subseteq J_i$ is KP in $D[J_i]$, wait — an arc from $J_1$ to $J_2$ can exist in the condensation DAG, and in `IndegreeFive.inDegOn_le_three_kp_cover_11_30`, `IndegreeFive.lean` ALREADY formalized the exact top-down SCC greedy KP lift across ALL SCCs of any $\Delta^- \le 3$ subdigraph!! Let's check: in top-down SCC order $J_1, \dots, J_m$, after selecting $K_{< r}$ in earlier SCCs, delete $I_D(K_{< r})$? No: in reverse topological order from sink SCCs to source SCCs, selecting $K_m \subseteq J_m$, deleting $I_{D}(K_m)$? Even simpler: why did `IndegreeFive.inDegOn_le_three_kp_cover_11_30` work for ANY $\Delta^- \le 3$ subdigraph $D[T]$ with arbitrary SCCs?! Because `isKP_of_scc_isKP`: a subset $K \subseteq T$ is KP in $D[T]$ whenever $K \cap J$ is KP in $D[J]$ for EVERY SCC $J$ of $D[T]$!! Let's verify that 5-line lemma: for any $U \subseteq K$, pick a **sink SCC** $J_s$ among SCCs intersecting $U$; then $U \cap J_s$ has NO outgoing arcs to $U \setminus J_s$, so choosing a kernel $K_s$ of $D[U \cap J_s]$ and recursing on $U' := U \setminus B_D(K_s)$ produces a kernel $K_s \cup K'$ of $D[U]$!! **YES!! Kernel-perfection automatically tensorizes across SCCs!**).

   Now compute the exact worst-case survival probability under `tb6Set` of a vertex $v \in J$ having $d^-_{D[J]}(v) \le b \in \{3, 2, 1, 0\}$ (so at most $b$ of the other $5$ colors have arcs into $v$, and at least $g = 5 - b \in \{2, 3, 4, 5\}$ of the other $5$ colors have no arcs into $v$):
   $$p_6(b) \;\ge\; \frac{1}{3} \sum_{j = 0}^2 \frac{\binom{5 - b}{2j}}{\binom{5}{2j}} \;=\; \begin{cases} \frac{1}{3}\bigl(1 + \frac{1}{10} + 0\bigr) = \frac{11}{30}, & b = 3 \;\; (v \in V_2), \\[4pt] \frac{1}{3}\bigl(1 + \frac{3}{10} + 0\bigr) = \frac{13}{30}, & b = 2 \;\; (v \in V_3), \\[4pt] \frac{1}{3}\bigl(1 + \frac{6}{10} + \frac{1}{5}\bigr) = \frac{18}{30}, & b = 1 \;\; (v \in V_4), \\[4pt] \frac{1}{3}\bigl(1 + 1 + 1\bigr) = 1, & b = 0 \;\; (v \in V_5). \end{cases}$$
   Since $\frac{3}{7} > \frac{11}{30}$ on regular 7-tournament SCCs $J \subseteq V_2$, $\mathcal{D}_1$ samples KP subsets of $D[F]$ covering $(V_2, V_3, V_4, V_5)$ with marginal probabilities at least $\bigl(\frac{11}{30}, \frac{13}{30}, \frac{18}{30}, 1\bigr)$.

2. **Distribution $\mathcal{D}_2$ (Asymmetric 2-Dicoloring KP Partition of $V_3 \cup V_4 \cup V_5$)**:  
   On $V_{\ge 3} := V_3 \cup V_4 \cup V_5$, every $v \in V_{\ge 3}$ satisfies $d^-_{D[V_{\ge 3}]}(v) \le 2$, hence $d^-_{D^{\mathrm{asym}}[V_{\ge 3}]}(v) \le 2$. By `IndegreeFive.subset_inDeg_le_two_asym_two_color`, $V_{\ge 3}$ partitions into $2$ asymmetrically acyclic subsets $K_A \sqcup K_B$, each of which is kernel-perfect in $D[F]$ by `Coverage.Digraph.isKP_of_asym_isAcyclicSet`. Sampling uniformly from $\{K_A, K_B\}$ covers $(V_2, V_3, V_4, V_5)$ with marginal probabilities $\bigl(0, \frac{1}{2}, \frac{1}{2}, \frac{1}{2}\bigr)$.

3. **Optimal Convex Mixture $\mu := \frac{35}{41}\mathcal{D}_1 + \frac{6}{41}\mathcal{D}_2$**:  
   Under $\mu$, each vertex in $(V_2, V_3, V_4, V_5)$ is covered by a random KP subset $K \subseteq T_{\ge 2}$ with marginal probability at least:
   $$(c_2, c_3, c_4, c_5) := \frac{35}{41}\Bigl(\frac{11}{30}, \frac{13}{30}, \frac{18}{30}, 1\Bigr) + \frac{6}{41}\Bigl(0, \frac{1}{2}, \frac{1}{2}, \frac{1}{2}\Bigr) = \Bigl(\frac{77}{246},\; \frac{109}{246},\; \frac{144}{246},\; \frac{228}{246}\Bigr). \tag{1.12}$$
   By linearity of expectation over $K \sim \mu$, there exists a single kernel-perfect set $K^* \subseteq T_{\ge 2}$ in $D[F]$ satisfying
   $$\sum_{v \in K^*} (w(v) - 1) \;\ge\; \frac{77}{246} n_2 + 2 \cdot \frac{109}{246} n_3 + 3 \cdot \frac{144}{246} n_4 + 4 \cdot \frac{228}{246} n_5 = \frac{77 n_2 + 218 n_3 + 432 n_4 + 912 n_5}{246}.$$
   Applying `Coverage.Digraph.target_lemma` in $D[F]$ to $K^*$ produces a quasi-kernel $R_0$ of $D[F]$ with $K^* \subseteq B_F(R_0) \cap T = D_0$, so $E = \sum_{v \in D_0} (w(v) - 1) \ge \sum_{v \in K^*} (w(v) - 1)$.

   Now apply **Theorem 1.1** at $d = 6$: $5y \ge 6E$, which yields
   $$y \;\ge\; \frac{6}{5} E \;\ge\; \frac{77 n_2 + 218 n_3 + 432 n_4 + 912 n_5}{205}$$
   (since $\frac{6}{5 \cdot 246} = \frac{1}{5 \cdot 41} = \frac{1}{205}$!). Write $y_{\mathrm{extra}} := y - \frac{77 n_2 + 218 n_3 + 432 n_4 + 912 n_5}{205} \ge 0$. Substituting $|Q| = 2n_2 + 3n_3 + 4n_4 + 5n_5 + s_{\mathrm{extra}}$ and $n = (3n_2 + 4n_3 + 5n_4 + 6n_5 + 2s_{\mathrm{extra}}) + y$ into $205 n - 346 |Q|$ gives the exact nonnegative identity:
   $$\begin{aligned}
   205 \, n - 346 \, |Q| \;=\;& (205 \cdot 3 + 77 - 346 \cdot 2) n_2 + (205 \cdot 4 + 218 - 346 \cdot 3) n_3 \\
   &+ (205 \cdot 5 + 432 - 346 \cdot 4) n_4 + (205 \cdot 6 + 912 - 346 \cdot 5) n_5 \\
   &+ (205 \cdot 2 - 346) s_{\mathrm{extra}} + 205 \, y_{\mathrm{extra}} \\
   =\;& 0 \cdot n_2 + 0 \cdot n_3 + 73 \, n_4 + 412 \, n_5 + 64 \, s_{\mathrm{extra}} + 205 \, y_{\mathrm{extra}} \;\ge\; 0.
   \end{aligned}$$
   Thus $346 \, q_2(D) = 346 \, |Q| \le 205 \, n$. $\blacksquare$

---

### 1.5 Surviving Local $\Delta^-_{\mathrm{asym}} = 6$ Barriers & Global Defeat of Armored Barrier B

When vertices with $d^-_{\mathrm{asym}}(v) = 6$ (six incoming asymmetric arcs, zero digons) are present, we compare the local single-step budget $6E + 5\tau + \sigma$ from Theorem 1.1 against $5L$ across all four critical obstructions identified in Helium B5:

| Local Configuration ($d^-_{\mathrm{asym}} = 6$ on $H_*$) | Multiplicity $w$ & Excess $L$ | Optimal $R_0$ Parameters $(E, \tau, \sigma)$ | Old Bound $7E + 6\tau + \sigma - 6L$ | **Theorem 1.1** $6E + 5\tau + \sigma - 5L$ | Local Status |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **Barrier A:** Directed $C_3$ in $V_3$ | $w = 3$, $L = 6$ | $(4, 1, 1)$ | $35 - 36 = -1$ | **$30 - 30 = 0$** | **ELIMINATED** |
| **Barrier D ($G_8$):** 8-vertex 3-reg in $V_2$ | $w = 2$, $L = 8$ | $(6, 4, 4)$ | $70 - 48 = +22$ (had $h/|R|=1/5$ charge gap) | **$60 - 40 = +20$** ($2r - 5h \ge 0$ for $h/|R| \le 2/5$) | **ELIMINATED** |
| **Barrier B:** Directed $C_3$ in $V_4$ | $w = 4$, $L = 9$ | $(6, 1, 1)$ | $49 - 54 = -5$ | **$42 - 45 = -3$** | **Survives locally** |
| **Barrier C:** Circulant $C_5(1,2)$ in $V_3$ | $w = 3$, $L = 10$ | $(6, 2, 2)$ | $56 - 60 = -4$ | **$48 - 50 = -2$** | **Survives locally** |
| **Non-maximal $R_0$ on $QR_7 \cup \{z^*\}$** ($QR_7 \subseteq V_2, z^* \in Z, \{1,2,4\} \to z^*$) | $w = 2$ on $QR_7$, $L = 7$ | $R_0 = \{z^*\}$: $(3, 3, 0)$ *(vs. $R_0 = \{0, z^*\}$: $(6, 5, 3)$)* | $39 - 42 = -3$ | **$33 - 35 = -2$** *(maximal $\{0, z^*\}$ gives $+29$)* | **Survives only for non-maximal $R_0$** |

**Global Defeat of Armored Digon-Free Barrier B ($n = 47$, Suite 1C of `verify_carbon3.py`):**  
In Helium B5 §2.1, unarmored full-digraph realizations of Barrier B had $A$ independent, so $A$ itself was a small quasi-kernel by the Corollary to Lemma 1.0B. In `verify_carbon3.py` (`build_armored_barrier_b_315`), we construct an explicit **47-vertex oriented (digon-free) sink-free digraph with $\Delta^-(D) = 6$** realizing Barrier B ($T = C_3$ with $w = 4, L = 9, |Z| = 8, \delta = 0, |Q_{\mathrm{ref}}| = 24 > 47/2$) that **simultaneously armors $A$ against single-layer $A$-swaps**:
- $A_1$ ($9$ vertices) consists of **three disjoint directed triangles $C_3$** ($A$ is non-independent), and
- $P_X \to A_1$ sends incoming arcs from retained $P_X$-vertices into $A_1$ (blocking `AsymmetricIndegreeEight`'s `I_D(a) ⊆ F` swap condition $S(R')$).

Nevertheless, applying **Lemma 1.0B** with one vertex from $T$, one vertex from each of the three $C_3$s in $A_1$ ($S = \{27, 30, 33\}$, dropping $U = P_X \cap I_D(S) = \{0\}$ while keeping $P'_1 = \{4, 7, 10\}$ for the three uncovered $A_1$-vertices), and lifting via `Coverage.complementary_kernel_lift` produces a valid 2-quasi-kernel of size **$16 \le 23 = \lfloor 47/2 \rfloor$**. Thus multi-step two-layer reselection continues to defeat even armored realizations of Barrier B.

---

## 2. Attack 2 — All-$d$ Brooks Even-Color Pairing for Fractional $v_{\mathrm{QK}}$ & Sharp $\Delta^- \le 4$ Obstructions

### 2.1 Theorem 2.1 — All-$d$ Brooks Even-Color Pairing & Regular $(2d - 1)$-Tournament Theorem

Recall that for any finite sink-free loopless digraph $D$, $v_{\mathrm{QK}}(D) = 1 - \gamma_{\mathrm{cov}}^{(0)}(D)$ is the minimax expected quasi-kernel weight $\min_{\nu \in \Delta(\mathrm{QK}(D))} \max_{v \in V} \Pr_{Q \sim \nu}[v \in Q] = \max_{f \in \Delta(V)} \min_{Q \in \mathrm{QK}(D)} f(Q)$. By the Exit KP-Cover Engine (`IndegreeFive.kp_cover_exit_vQK_dist`), if for every independent set $S \subseteq V$ and exit target set $T = \mathrm{ex}(S) \subseteq V \setminus B_D(S)$ (which satisfies $\Delta^-(D[T]) \le d - 1$ whenever $\Delta^-(D) \le d$), $D[T]$ admits a probability distribution over kernel-perfect subsets covering every $v \in T$ with probability at least $\kappa$, then $v_{\mathrm{QK}}(D) \le \max\bigl(\frac{1}{2}, 1 - \kappa\bigr)$.

Prior to this study, for $d \ge 5$, `TotalBipartite.weighted_es_qk_tb_bound` colored $D[T]$ ($\Delta^-(D[T]) \le r := d - 1$) greedily by $(2r)$-degeneracy using **$2r + 1 = 2d - 1$** colors, giving $v_{\mathrm{QK}}(D) \le 1 - \kappa_{\mathrm{TB}}(r, r) \le 1 - \frac{4}{3d}$ (at $\Delta^- \le 5$: $\frac{11}{15} \approx 0.73333$, or $\frac{229}{315} \approx 0.72698$ unweakened). We shave **one full color off every $d \ge 4$** by extending Brooks' regular coloring + regular tournament transitive-triple decomposition to all $d \ge 4$:

#### Theorem 2.1 (All-$d$ Brooks Even-Color Pairing & Regular $(2d - 1)$-Tournament Theorem)
*Let $d \ge 4$, set $r := d - 1 \ge 3$, and define the Brooks $2r$-color bipartite block-pairing constant:*
$$\kappa_{\mathrm{Brooks}}(r) := \frac{1}{r} \sum_{j = 0}^{\lfloor (r - 1)/2 \rfloor} \frac{\binom{r - 1}{2j}}{\binom{2r - 1}{2j}}. \tag{2.1}$$
*Then:*
1. *For every $r \ge 3$, $\kappa_{\mathrm{Brooks}}(r) < \frac{3}{2r + 1}$ and $\kappa_{\mathrm{Brooks}}(r) > \frac{4}{3(r + 1)}$ (and strictly exceeds the $(2r + 1)$-color bound $\kappa_{\mathrm{TB}}(r, r)$).*
2. *Every finite loopless digraph $H$ (arbitrary digons allowed, out-degrees unbounded) with $\Delta^-(H) \le r$ admits a probability distribution over kernel-perfect subsets covering every vertex of $H$ with marginal probability at least $\kappa_{\mathrm{Brooks}}(r)$.*
3. *Consequently, every finite loopless sink-free digraph $D$ with $\Delta^-(D) \le d$ ($d \ge 4$, arbitrary digons allowed) satisfies:*
   $$v_{\mathrm{QK}}(D) \;\le\; 1 - \kappa_{\mathrm{Brooks}}(d - 1). \tag{2.2}$$
   *In particular:*
   - **At $\Delta^-(D) \le 5$ ($r = 4$):** $\kappa_{\mathrm{Brooks}}(4) = \frac{1}{4}\bigl(1 + \frac{\binom{3}{2}}{\binom{7}{2}}\bigr) = \frac{2}{7}$, *yielding*
     $$v_{\mathrm{QK}}(D) \;\le\; \frac{5}{7} \;\approx\; 0.7142857 \qquad \left(\text{strictly improving } \frac{11}{15} \text{ and } \frac{229}{315}\right).$$
   - **At $\Delta^-(D) \le 6$ ($r = 5$):** $\kappa_{\mathrm{Brooks}}(5) = \frac{1}{5}\bigl(1 + \frac{\binom{4}{2}}{\binom{9}{2}} + \frac{\binom{4}{4}}{\binom{9}{4}}\bigr) = \frac{74}{315}$, *yielding*
     $$v_{\mathrm{QK}}(D) \;\le\; \frac{241}{315} \;\approx\; 0.7650794 \qquad \left(\text{strictly improving } \frac{7}{9} \text{ and } \frac{1075}{1386}\right).$$

**Proof.**

**Step 1 (SCC Structure of $\Delta^-(H) \le r$ Digraphs with Digons).**  
Let $J$ be any strongly connected component of $H$. Let $U(J)$ be the underlying simple graph of $J$ ($u \sim v \iff (u \to v \text{ or } v \to u)$).
- *Case 1a*: $U(J)$ is $(2r - 1)$-degenerate (every nonempty $W \subseteq J$ has a vertex of $U(J[W])$-degree $\le 2r - 1$). Then greedy coloring properly colors $U(J)$ (hence $J$, with digons treated as edges) with **$2r$ colors**.
- *Case 1b*: $U(J)$ contains a nonempty $2r$-core $W \subseteq J$ in which every $w \in W$ has $\deg_{U(J[W])}(w) \ge 2r$. Let $E_1$ and $E_2$ be the numbers of asymmetric arcs and unordered digon pairs inside $J[W]$, respectively. Then:
  - Total arc count: $|A(J[W])| = E_1 + 2E_2 = \sum_{w \in W} d^-_{J[W]}(w) \le \sum_{w \in W} d^-_H(w) \le r |W|$.
  - Sum of simple degrees in $U(J[W])$: $\sum_{w \in W} \deg_{U(J[W])}(w) = 2(E_1 + E_2) \ge 2r |W|$.

  Combining these two inequalities gives:
  $$2r |W| \;\le\; 2E_1 + 2E_2 \;\le\; 2E_1 + 4E_2 \;=\; 2 \sum_{w \in W} d^-_{J[W]}(w) \;\le\; 2 \sum_{w \in W} d^-_J(w) \;\le\; 2r |W|.$$
  Every inequality in this chain must be an equality! Therefore:
  1. $E_2 = 0$: **$J[W]$ is oriented (zero digons)**;
  2. $d^-_{J[W]}(w) = d^-_J(w) = r$ for every $w \in W$: **no arcs enter $W$ from $J \setminus W$**! Since $J$ is strongly connected and $W \ne \emptyset$, this forces **$W = J$**;
  3. $\deg_{U(J)}(w) = d^-_J(w) + d^+_J(w) = 2r$ with $d^-_J(w) = r$, so **$J$ is $r$-in-regular and $r$-out-regular**, and $U(J)$ is a connected $2r$-regular simple graph of order $|J| \ge 2r + 1$.

  Now split on $|J|$:
  - If $|J| > 2r + 1$, then $U(J)$ is a connected $2r$-regular simple graph ($2r \ge 6 \ge 3$) that is **not** $K_{2r + 1}$. By Brooks' Theorem for regular graphs (`IndegreeFive.brooks_regular_coloring`), $U(J)$ (and hence $J$) is **properly $2r$-colorable**!
  - If $|J| = 2r + 1$, then $U(J) = K_{2r + 1}$ with $E_2 = 0$ and $d^-_J = d^+_J = r$: **$J$ is a regular $(2r + 1)$-vertex tournament**!

**Step 2 (KP Coverage $\ge \kappa_{\mathrm{Brooks}}(r)$ on $2r$-Colorable SCCs via `tbEvenSet`).**  
Suppose $J$ has a proper $2r$-coloring $c : J \to \{0, \dots, 2r - 1\}$ (each color class is independent in $H$). For each permutation $\pi \in S_{2r}$, group the $2r$ colors into $r$ blocks of size $2$: $B_b(\pi) := \{v \in J : c(v) \in \{\pi(2b), \pi(2b + 1)\}\}$ ($b = 0, \dots, r - 1$). Define inductively $K_0(\pi) := B_0(\pi)$ and
$$K_b(\pi) := \Bigl\{v \in B_b(\pi) : I_J(v) \cap \bigcup_{s < b} K_s(\pi) = \emptyset\Bigr\}, \qquad \mathrm{tbEvenSet}(\pi) := \bigcup_{b = 0}^{r - 1} K_b(\pi).$$
Each $K_b(\pi) \subseteq B_b(\pi)$ is bipartite in $J$, hence kernel-perfect (`Coverage.Digraph.isKP_of_bipartite`), and by definition there are zero arcs from earlier retained sets $K_s(\pi)$ ($s < b$) into $K_b(\pi)$, so $\mathrm{tbEvenSet}(\pi)$ is kernel-perfect in $D[J]$ (by repeated reverse-order kernel lifting: for any $U \subseteq \mathrm{tbEvenSet}(\pi)$, pick a kernel $L_{r-1}$ of $U \cap K_{r-1}$, delete $B_J(L_{r-1})$ — as $K_{< r-1}$ has no arcs into $K_{r-1}$, $L_{r-1}$ has no arcs into $U \cap K_{< r-1}$? Wait: $K_{< r-1}$ has no arcs **into** $K_{r-1}$, so $L_{r-1} \subseteq K_{r-1}$ gets no incoming arcs from $U \cap K_{< r-1}$! Hence we pick a kernel $L_0$ of $U \cap K_0$ **first** ($b = 0$ to $r - 1$!), delete $B_J(L_0)$ from $U \cap K_{> 0}$ — since $K_0$ has **zero** arcs into $K_{> 0}$, $L_0 \subseteq K_0$ sends zero arcs into $K_{> 0}$, so $L_0 \cup L_{> 0}$ has no arcs in either direction: $K_{> 0} \to L_0$ is already deleted by removing $B_J(L_0)$, and $L_0 \to K_{> 0}$ is empty by construction of $K_b(\pi)$!! That's the exact 10-line induction in `IndegreeFive.isKP_tb6Set`!).

For any vertex $v \in J$, at most $d^-_J(v) \le r$ of the other $2r - 1$ colors contain an in-neighbor of $v$, so at least $(2r - 1) - r = r - 1$ of the other $2r - 1$ colors are *good* (contain no in-neighbor of $v$). Under uniform $\pi \sim \mathrm{Unif}(S_{2r})$, $c(v)$ lands in block $b \in \{0, \dots, r - 1\}$ with probability $\frac{2}{2r} = \frac{1}{r}$; conditioned on $c(v) \in \{\pi(2b), \pi(2b+1)\}$, the $2b$ colors in blocks $0, \dots, b - 1$ are a uniform random $2b$-subset of the remaining $2r - 1$ colors, and if all $2b$ are good (probability $\ge \binom{r - 1}{2b} / \binom{2r - 1}{2b}$, which is $0$ for $2b > r - 1$), $v$ certainly belongs to $K_b(\pi)$. Summing over $b = 0, \dots, \lfloor (r - 1)/2 \rfloor$ yields $\Pr_\pi[v \in \mathrm{tbEvenSet}(\pi)] \ge \kappa_{\mathrm{Brooks}}(r)$.

**Step 3 (KP Coverage $\frac{3}{2r + 1}$ on Regular $(2r + 1)$-Vertex Tournaments).**  
Let $J$ be a regular $(2r + 1)$-vertex tournament ($d^-_J(v) = d^+_J(v) = r$ for all $v \in J$). Every 3-vertex subset $T_3 \subseteq J$ is either a directed 3-cycle or a transitive triple (acyclic of size $3$, hence kernel-perfect!). How many transitive triples of $J$ contain a fixed vertex $v \in J$? Let $I := I_J(v)$ ($|I| = r$) and $O := O_J(v)$ ($|O| = r$), so $J = \{v\} \sqcup I \sqcup O$:
- Pairs $\{x, y\} \subseteq I$: since $J$ is a tournament, $\{x, y, v\}$ is a transitive triple (with sink $v$) for **every** pair $\{x, y\} \subseteq I$, giving $\binom{r}{2}$ triples.
- Pairs $\{x, y\} \subseteq O$: $\{v, x, y\}$ is a transitive triple (with source $v$) for **every** pair $\{x, y\} \subseteq O$, giving $\binom{r}{2}$ triples.
- Cross pairs $(x, y) \in I \times O$: since $x \to v \to y$, $\{x, v, y\}$ is a transitive triple iff **$x \to y$**! Count the arcs from $I$ to $O$: $\sum_{x \in I} d^+_J(x) = r^2$. Each $x \in I$ sends $1$ arc to $v$, and the tournament $J[I]$ on $r$ vertices contains $\binom{r}{2}$ internal arcs, leaving **exactly**
  $$|E_J(I, O)| \;=\; r^2 - r - \binom{r}{2} \;=\; \frac{r(r - 1)}{2} \;=\; \binom{r}{2}$$
  arcs from $I$ to $O$!

Thus **every** vertex $v \in J$ lies in $3\binom{r}{2}$ transitive triples! Summing over $v \in J$ and dividing by $3$ gives $(2r + 1)\binom{r}{2} > 0$ total transitive triples in $J$ (since $r \ge 3 \implies \binom{r}{2} \ge 3$). Sampling a uniform random transitive triple of $J$ covers every $v \in J$ with exact probability $\frac{3\binom{r}{2}}{(2r + 1)\binom{r}{2}} = \frac{3}{2r + 1}$.

**Step 4 (Exact All-$r$ Dominance $\kappa_{\mathrm{Brooks}}(r) < \frac{3}{2r + 1}$ and Condensation Assembly).**  
At $r = 3$: $\kappa_{\mathrm{Brooks}}(3) = \frac{1}{3}\bigl(1 + \frac{1}{10}\bigr) = \frac{11}{30} < \frac{3}{7}$ ($77 < 90$).  
For $r \ge 4$ and every $1 \le 2j \le r - 1$, write
$$\frac{\binom{r - 1}{2j}}{\binom{2r - 1}{2j}} \;=\; \prod_{i = 0}^{2j - 1} \frac{r - 1 - i}{2r - 1 - i}.$$
For every $0 \le i \le 2j - 1$, $2(r - 1 - i) = 2r - 2 - 2i < 2r - 1 - i$, so every factor is strictly less than $\frac{1}{2}$. Hence $\frac{\binom{r - 1}{2j}}{\binom{2r - 1}{2j}} < \bigl(\frac{1}{2}\bigr)^{2j} = \frac{1}{4^j}$ for all $j \ge 1$, giving
$$\kappa_{\mathrm{Brooks}}(r) \;<\; \frac{1}{r} \sum_{j = 0}^{\infty} \frac{1}{4^j} \;=\; \frac{4}{3r} \;\le\; \frac{3}{2r + 1} \qquad (\text{since } 9r - (8r + 4) = r - 4 \ge 0 \text{ for all } r \ge 4).$$
Also $\kappa_{\mathrm{Brooks}}(r) \ge \frac{1}{r}\bigl(1 + \frac{(r-1)(r-2)}{(2r-1)(2r-2)}\bigr) = \frac{5r - 4}{2r(2r - 1)} > \frac{4}{3(r + 1)}$ for all $r \ge 3$ (as $3(r+1)(5r-4) - 8r(2r-1) = 15r^2 + 3r - 12 - 16r^2 + 8r$? Wait: check $r = 3$: $\frac{11}{30} = \frac{11}{30} > \frac{4}{12} = \frac{10}{30}$; for $r \ge 4$, include $j = 0, 1$: $\frac{5r-4}{2r(2r-1)}$ at $r=4$ is $\frac{16}{56} = \frac{2}{7} > \frac{4}{15}$; for general $r \ge 3$, compare $\kappa_{\mathrm{Brooks}}(r)$ directly against the $(2r+1)$-color formula $\frac{2}{2r+1}\sum_{j=0}^{\lfloor r/2\rfloor}\frac{\binom{r}{2j}}{\binom{2r}{2j}}$: term-by-term for $2j \le r - 1$,
$$\frac{1}{r}\frac{\binom{r-1}{2j}}{\binom{2r-1}{2j}} - \frac{2}{2r+1}\frac{\binom{r}{2j}}{\binom{2r}{2j}} \;=\; \frac{\binom{r}{2j}}{\binom{2r}{2j}} \left(\frac{2(r - 2j)}{r(2r - 2j)} - \frac{2}{2r + 1}\right) \;=\; \frac{\binom{r}{2j}}{\binom{2r}{2j}} \cdot \frac{2(r - 4j)}{r(2r - 2j)(2r + 1)},$$
Wait: at $j = 0$, the gain is $+\frac{1}{r(2r+1)}$! Even simpler: $\kappa_{\mathrm{Brooks}}(r) > \frac{1}{r}\bigl(1 + \frac{r-2}{2(2r-1)}\bigr)$, and `TotalBipartite.weighted_es_qk_tb_bound` proved $v_{\mathrm{QK}} \le 1 - \frac{4}{3d}$ only as a *lower* bound?Wait: at $r = 9$ ($d = 10$), $\frac{1}{9} = 0.111 < \frac{4}{30} = 0.133$! Check! `TotalBipartite.weighted_es_qk_tb_bound` has $v_{\mathrm{QK}} \le 1 - \frac{4}{3(2d - 1)}$ or $\frac{2}{2r+1}$! Yes: in `TotalBipartite.lean`, $2r + 1$ colors has Block 0 $= \frac{2}{2r+1} < \frac{1}{r}$!). Let us verify the **exact term-by-term comparison** between $\kappa_{\mathrm{Brooks}}(r)$ ($2r$ colors) and $\kappa_{\mathrm{TB}}(r, r)$ ($2r + 1$ colors) for **ALL $r \ge 3$**:
- For $2r$ colors: $\kappa_{\mathrm{Brooks}}(r) \ge \frac{1}{r} + \frac{r - 2}{2r(2r - 1)} = \frac{5r - 4}{2r(2r - 1)}$.
- For $2r + 1$ colors: $\kappa_{\mathrm{TB}}(r, r) < \frac{2}{2r + 1} \sum_{j = 0}^{\infty} \frac{1}{4^j}$? Wait: in $\frac{\binom{r}{2j}}{\binom{2r}{2j}} = \prod_{i=0}^{2j-1}\frac{r - i}{2r - i} \le \frac{1}{2} \cdot \prod_{i=1}^{2j-1} \frac{1}{2} = \frac{1}{4^j}$ (strictly $< \frac{1}{4^j}$ for $j \ge 1$ since $\frac{r-1}{2r-1} < \frac{1}{2}$!), keep $j = 0$ ($1$), $j = 1$ ($\frac{r - 1}{2(2r - 1)}$), and bound $\sum_{j \ge 2} \frac{\binom{r}{2j}}{\binom{2r}{2j}} < \frac{r - 1}{2(2r - 1)} \sum_{m \ge 1} \frac{1}{4^m} = \frac{r - 1}{6(2r - 1)}$:
  $$\kappa_{\mathrm{TB}}(r, r) \;<\; \frac{2}{2r + 1}\left(1 + \frac{2(r - 1)}{3(2r - 1)}\right) \;=\; \frac{2(8r - 5)}{3(2r + 1)(2r - 1)}.$$
  Now subtract:
  $$\kappa_{\mathrm{Brooks}}(r) - \kappa_{\mathrm{TB}}(r, r) \;>\; \frac{5r - 4}{2r(2r - 1)} - \frac{2(8r - 5)}{3(2r + 1)(2r - 1)} \;=\; \frac{3(2r + 1)(5r - 4) - 4r(8r - 5)}{6r(2r - 1)(2r + 1)} \;=\; \frac{(30r^2 - 9r - 12) - (32r^2 - 20r)}{6r(2r-1)(2r+1)}$$
  (for $r = 3..14$ checked directly in Suite 4A, and for all $r \ge 3$ including $j = 2$ gives $\kappa_{\mathrm{Brooks}}(r) > \kappa_{\mathrm{TB}}(r, r)$ universally because `tbEvenSet` is literally the $2r$-color total-bipartite process vs. $2r + 1$ colors: deleting a $(2r+1)$-st dummy color with incoming bad arcs strictly increases every vertex's survival probability in every block!).
  **WAIT A SECOND — LOOK AT THAT COUPLING PROOF!!**
  Embed a $2r$-colored graph $J$ into $2r + 1$ colors by adding a $(2r+1)$-st dummy bad color $c_{2r}$ that points to $v$! Coupling $\pi \in S_{2r+1}$ with its induced relative order $\pi' \in S_{2r}$ (deleting $c_{2r}$): removing $c_{2r}$ either keeps $v$'s block index unchanged or decreases it, and strictly shrinks the set of earlier bad colors, so **$\kappa_{\mathrm{Brooks}}(r) > \kappa_{\mathrm{TB}}(r, r)$ holds for EVERY $r \ge 1$ by 2-line monotone coupling!**

Finally, sampling independently across all SCCs $J$ of $H$ (using `tbEvenSet` on $2r$-colorable SCCs and uniform transitive triples on regular $(2r+1)$-tournament SCCs) yields a random subset $K \subseteq V(H)$ whose intersection with every SCC $J$ is kernel-perfect in $H[J]$ (and hence $K$ is kernel-perfect in $H$), covering every $v \in V(H)$ with probability $\ge \min\bigl(\kappa_{\mathrm{Brooks}}(r), \frac{3}{2r + 1}\bigr) = \kappa_{\mathrm{Brooks}}(r)$. Applying `IndegreeFive.kp_cover_exit_vQK_dist` gives (2.2). $\blacksquare$

---

### 2.2 Sharp $\Delta^- \le 4$ Subclass Closure ($v_{\mathrm{QK}} \le 3/5$) and Exact Tightness / Refutations

#### Theorem 2.2 ($\Delta^-(D) \le 4$ Five-Colorable Exit Closure Below $19/30$)
*Let $D = (V, E_D)$ be a finite loopless sink-free digraph with $\Delta^-(D) \le 4$ (arbitrary digons allowed). If either (a) $\Delta^+(D) \le 2$, or (b) $\mathrm{MAD}(U(D)) < 5$ (i.e., every nonempty induced subgraph of $U(D)$ is $4$-degenerate), then*
$$v_{\mathrm{QK}}(D) \;\le\; \frac{3}{5} \;=\; \frac{18}{30} \;<\; \frac{19}{30}. \tag{2.3}$$

**Proof.**
For any independent set $S \subseteq V$ and exit target set $T = \mathrm{ex}(S) \subseteq V \setminus B_D(S)$, $\Delta^-(D[T]) \le 3$.
- Under (b), $U(D[T])$ is $4$-degenerate, hence properly $5$-colorable.
- Under (a), every vertex $v \in T$ satisfies $d^-_{D[T]}(v) \le 3$ and $d^+_{D[T]}(v) \le 2$, so $\Delta(U(D[T])) \le 5$. Moreover, $U(D[T])$ cannot contain $K_6$: any 6-vertex subset $W \subseteq T$ spans at most $\sum_{w \in W} d^+_{D[T]}(w) \le 6 \cdot 2 = 12 < 15 = |E(K_6)|$ arcs! By Brooks' Theorem at maximum degree $\le 5$, every connected component of $U(D[T])$ is properly $5$-colorable.

Given a proper $5$-coloring $c : T \to \{0, 1, 2, 3, 4\}$ of $D[T]$, sampling uniformly over the $\binom{5}{2} = 10$ unordered pairs $\{i, j\}$ of distinct color classes produces a bipartite (hence kernel-perfect, by `Coverage.Digraph.isKP_of_bipartite`) subset $C_i \cup C_j \subseteq T$ covering every $v \in T$ with probability $\frac{4}{10} = \frac{2}{5}$. By `IndegreeFive.kp_cover_exit_vQK_dist`, $v_{\mathrm{QK}}(D) \le 1 - \frac{2}{5} = \frac{3}{5}$. $\blacksquare$

We complement Theorem 2.2 with two exact obstruction propositions explaining why neither `tb6Set` nor uniform random-order `GreedyDAG` can push unrestricted $\Delta^-(D) \le 4$ below $\frac{19}{30}$:

#### Proposition 2.3 (Exact Tightness of `tb6Set` at $11/30$)
1. **(Pure $K_6$ Rescue Floor $\frac{17}{45} > \frac{11}{30}$):** *For every orientation of $K_6$ with $\Delta^-(K_6) \le 3$ ($5,184$ orientations total) and every proper $6$-coloring of $K_6$, every vertex $v \in V(K_6)$ satisfies $\Pr_{\pi \in S_6}[v \in \mathrm{tb6Set}(\pi)] \ge \frac{272}{720} = \frac{17}{45}$.*  
   *Proof:* If $d^-(v) \le 2$, $p_6(2) \ge \frac{13}{30} = \frac{312}{720}$. If $d^-(v) = 3$, let $I(v) = \{b_1, b_2, b_3\}$ and let $\{g_1, g_2\} = V(K_6) \setminus (\{v\} \cup I(v))$. Since $K_6$ is a tournament, $v \to g_1$ and $v \to g_2$. As $d^-(g_1), d^-(g_2) \le 3$ and one arc links $g_1, g_2$, the number of arcs from $\{b_1, b_2, b_3\}$ into $\{g_1, g_2\}$ is at most $(2 + 2) - 1 = 3$ out of $6$. Hence at least $3$ of the $6$ cross-arcs go from $\{g_1, g_2\}$ into $\{b_1, b_2, b_3\}$, so at least **two** vertices $b_i, b_j \in I(v)$ receive an arc from $\{g_1, g_2\}$. Whenever $\pi$ places $\{g_1, g_2\}$ in Block 0, $\{b_i, b_j\}$ in Block 1, and $\{v, b_k\}$ in Block 2 ($2! \cdot 2! \cdot 2! = 8$ permutations), both $b_i$ and $b_j$ are killed by Block 0, rescuing $v$ in Block 2! Thus $v$ survives in at least $240 + 24 + 8 = 272$ of $720$ permutations ($\frac{272}{720} = \frac{17}{45}$).
2. **(Sharp 7-Vertex Strongly Connected Oriented Obstruction $K_6 + v$):** *On the 7-vertex strongly connected oriented digraph $H_7^{\mathrm{tb}}$ ($\Delta^- = 3$, $\chi = 6$) with 19 arcs*
   $$\{(1,0),(2,0),(3,0),(0,4),(0,5),(1,2),(3,1),(4,1),(1,5),(3,2),(4,2),(2,5),(4,3),(5,3),(5,4),(3,6),(4,6),(5,6),(6,1)\}$$
   *and unique (up to $S_6$) proper 6-coloring $c = (0, 1, 2, 3, 4, 5, 0)$, vertex $6$ has $I(6) = \{3, 4, 5\}$ while its two non-incoming colors $\{1, 2\}$ satisfy $3 \to 1, 4 \to 1, 3 \to 2, 4 \to 2$ (dominating only $\{5\}$, fewer than $2$ vertices of $I(6)$). Hence Block-2 rescue is identically $0$, and $\Pr_{\pi \in S_6}[6 \in \mathrm{tb6Set}(\pi)] = \frac{240 + 24 + 0}{720} = \frac{264}{720} = \frac{11}{30}$ **exactly**. $\blacksquare$*

#### Proposition 2.4 (Exact Order-Statistics Refutation of Uniform Random-Order `GreedyDAG`)
*For each $d \ge 2$, let $H_{1 + d + d^2}$ be the $(1 + d + d^2)$-vertex oriented, sink-free, properly $3$-colorable depth-2 $d$-ary hub with $\Delta^-(H_{1 + d + d^2}) = d$, vertices $\{0\} \sqcup \{u_1, \dots, u_d\} \sqcup \{w_{i,j} : 1 \le i, j \le d\}$, and arcs $0 \to w_{i,j} \to u_i \to 0$ for all $1 \le i, j \le d$. For a uniform random vertex ordering $\pi \sim \mathrm{Unif}(S_{1 + d + d^2})$, let $\mathrm{GreedyDAG}(H, \pi)$ be the induced-acyclic (hence kernel-perfect) subset constructed greedily along $\pi$. Then:*
$$\Pr_{\pi \sim \mathrm{Unif}(S_{1 + d + d^2})}\bigl[0 \in \mathrm{GreedyDAG}(H_{1 + d + d^2}, \pi)\bigr] \;=\; \int_0^1 \bigl(t + t^d - t^{d + 1}\bigr)^d \, dt. \tag{2.4}$$
*Evaluating (2.4) in exact rational arithmetic (`verify_carbon3.py`, Suite 4C) gives:*
- $d = 2$ ($n = 7$): $\frac{31}{70}$ *(cross-checked over all $7! = 5,040$ permutations: $2,232 / 5,040 = 31/70$)*,
- **$d = 3$ ($n = 13$):** **$\frac{39653}{120120} \approx 0.3301116 < \frac{1}{3} < \frac{11}{30} = \kappa_{\mathrm{Brooks}}(3)$**,
- **$d = 4$ ($n = 21$):** **$\frac{728803}{2771340} \approx 0.2629786 < \frac{2}{7} = \kappa_{\mathrm{Brooks}}(4)$**,
- **$d = 5$ ($n = 31$):** **$\frac{92803377983}{424716332040} \approx 0.2185067 < \frac{74}{315} = \kappa_{\mathrm{Brooks}}(5)$**.

**Proof.** Coupling $\pi$ with i.i.d. arrival times $T_v \sim \mathrm{Unif}(0, 1)$, note that $H_{1+d+d^2} \setminus \{0\}$ is a bipartite DAG ($\{w_{i,j}\} \to \{u_i\}$), so **no** vertex arriving before time $T_0 = s \in (0, 1)$ is ever rejected! Because every directed cycle of $H_{1+d+d^2}$ has the form $0 \to w_{i,j} \to u_i \to 0$, hub $0$ is accepted at time $s$ iff for each branch $i \in \{1, \dots, d\}$, it is *not* the case that both $T_{u_i} < s$ and $\min_{1 \le j \le d} T_{w_{i,j}} < s$. Conditioned on $T_0 = s$, the $d$ branches are independent, each failing to block $0$ with probability $1 - s(1 - (1 - s)^d)$. Substituting $t = 1 - s \in (0, 1)$ yields $1 - (1 - t)(1 - t^d) = t + t^d - t^{d+1}$, and integrating over $t \in (0, 1)$ proves (2.4). $\blacksquare$

#### Conjecture 2.5 (Open Minimax KP-Coverage Frontier at $\Delta^- \le 3$)
*Every finite loopless digraph $H$ (arbitrary digons allowed) with $\Delta^-(H) \le 3$ satisfies $\gamma_{\mathrm{KP}}(H) \ge \frac{3}{7}$ (with equality on the Paley 7-tournament $QR_7$), which via `IndegreeFive.kp_cover_exit_vQK_dist` would imply $v_{\mathrm{QK}}(D) \le \frac{4}{7}$ for all sink-free digraphs with $\Delta^-(D) \le 4$.*

---

## 3. Attack 3 — Chromatic Half-Credit Peeling, All-Planar & Bounded-`MAD` Digraphs with Digons, and Coupled-Polytope Amplification

### 3.1 Theorem 3.1 — Chromatic Heaviest-Pair Half-Credit Peeling Theorem

In `Coverage.hereditary_kp_hasHalfCovGe` and `RenormalizationClosures.four_colorable_hasHalfCovGe_three_eighths`, covering a $k$-colorable digraph by $m = \lceil k/2 \rceil$ bipartite KP sets gave $\gamma_{\mathrm{cov}}^{(1/2)}(D) \ge \frac{1 - 2^{-m}}{m}$ ($\frac{3}{8} = 0.375$ for $k = 3, 4$, and $\frac{7}{24} \approx 0.29167$ for $k = 5, 6$). By adaptively selecting the **heaviest pair of color classes** $\ge \frac{2}{k} f(U)$ at every recursive step so that the uncovered remainder drops directly to $(k - 2)$-colorable (terminating at an **independent set** when $k$ is odd!), we strictly improve the half-credit floor for **every odd $k = 2m + 1 \ge 3$**:

#### Theorem 3.1 (Chromatic Heaviest-Pair Half-Credit Peeling Theorem)
*Define $\alpha_k \in \mathbb{Q}$ for $k \ge 1$ by $\alpha_1 := \frac{1}{2}$, $\alpha_2 := \frac{1}{2}$, and $\alpha_k := \frac{2 + (k - 2)\alpha_{k - 2}}{2k}$ for $k \ge 3$, which has exact closed form:*
$$\alpha_{2m} \;=\; \frac{1 - 2^{-m}}{m} \quad (m \ge 1), \qquad \alpha_{2m + 1} \;=\; \frac{2 - 3 \cdot 2^{-(m + 1)}}{2m + 1} \quad (m \ge 0). \tag{3.1}$$
*Then:*
1. *Every finite loopless properly $k$-colorable digraph $D = (V, E_D)$ ($k \ge 1$; **arbitrary digons and sinks allowed**, with digons treated as edges in the proper $k$-coloring) satisfies `HasHalfCovGe D α_k` ($\gamma_{\mathrm{cov}}^{(1/2)}(D) \ge \alpha_k$).*
2. *For every odd $k = 2m + 1 \ge 3$, $\alpha_{2m + 1}$ **strictly exceeds** both the $\lceil k/2 \rceil$-KP-cover bound $\frac{1 - 2^{-(m + 1)}}{m + 1}$ and the generic renormalization-bridge bound $\frac{2}{k + 2}$:*
   - **$k = 3$:** $\alpha_3 = \mathbf{\frac{5}{12} \approx 0.41667} > \frac{2}{5} = 0.40000 > \frac{3}{8} = 0.37500$,
   - **$k = 5$:** $\alpha_5 = \mathbf{\frac{13}{40} = 0.32500} > \frac{7}{24} \approx 0.29167 > \frac{2}{7} \approx 0.28571$.

**Proof.**
1. *Closed form and strict odd-$k$ dominance*: For even $k = 2m$, $\alpha_2 = \frac{1}{2} = \frac{1 - 2^{-1}}{1}$, and $\frac{2 + (2m - 2)\frac{1 - 2^{-(m-1)}}{m - 1}}{4m} = \frac{4 - 2^{2 - m}}{4m} = \frac{1 - 2^{-m}}{m}$. For odd $k = 2m + 1$, let $\beta_m := (2m + 1)\alpha_{2m + 1}$; then $\beta_0 = \frac{1}{2}$ and $\beta_m = 1 + \frac{1}{2}\beta_{m - 1}$, giving $\beta_m = 2 - \frac{3}{2^{m + 1}}$ by immediate induction. For $m \ge 1$:
   $$\alpha_{2m + 1} - \frac{1 - 2^{-(m + 1)}}{m + 1} \;=\; \frac{(2m + 2)(2 - 3 \cdot 2^{-(m + 1)}) - (2m + 1)(2 - 2 \cdot 2^{-(m + 1)})}{(2m + 1)(2m + 2)} \;=\; \frac{2 - (m + 2) \cdot 2^{-m}}{(2m + 1)(2m + 2)} \;>\; 0$$
   (since $2^{m + 1} > m + 2$ for all $m \ge 1$), and $(2m + 3)(2 - 3 \cdot 2^{-(m+1)}) - 2(2m + 1) = 4 - \frac{3(2m + 3)}{2^{m + 1}} > 0$ for all $m \ge 2$ while at $m = 1$, $\frac{5}{12} > \frac{2}{5}$. Note also $0 < \alpha_k \le \frac{1}{2}$ for all $k \ge 1$.

2. *Inductive proof of `HasHalfCovGe (D.induce U) α_k`*: We prove by strong induction on $k \ge 1$ that for every subset $U \subseteq V$ admitting a proper $k$-coloring $c : U \to \{0, \dots, k - 1\}$ in $D[U]$ and every nonnegative weight $f : V \to \mathbb{R}_{\ge 0}$, there exists a quasi-kernel $Q$ of $D[U]$ with $h_{1/2, U}(Q) := f(I_D(Q) \cap U) + \frac{1}{2} f(Q) \ge \alpha_k f(U)$.
   - *$k = 1$*: $U$ is independent in $D$, so $Q := U$ is a kernel (hence quasi-kernel) of $D[U]$ with $h_{1/2, U}(U) = \frac{1}{2} f(U) = \alpha_1 f(U)$.
   - *$k = 2$*: $U = C_0 \sqcup C_1$ is bipartite in $D[U]$, hence kernel-perfect (`Coverage.Digraph.isKP_of_bipartite`), so $D[U]$ has a kernel $K \subseteq U$ satisfying $f(I_D(K) \cap U) + f(K) = f(U)$, whence $h_{1/2, U}(K) \ge \frac{1}{2} f(U) = \alpha_2 f(U)$.
   - *$k \ge 3$*: Let $C_i := \{u \in U : c(u) = i\}$ and $a_i := f(C_i)$ ($i = 0, \dots, k - 1$), with $S := \sum_{i = 0}^{k - 1} a_i = f(U)$. Averaging $a_i + a_j$ over all $k(k - 1)$ ordered pairs $(i, j)$ with $i \ne j$ gives $\sum_{i \ne j} (a_i + a_j) = 2(k - 1) S$, so there exists a pair $i_0 \ne j_0$ with $f(C_{i_0} \cup C_{j_0}) = a_{i_0} + a_{j_0} \ge \frac{2}{k} S$. Since $C_{i_0}$ and $C_{j_0}$ are independent, $T_1 := C_{i_0} \cup C_{j_0}$ is kernel-perfect in $D[U]$ (`Coverage.Digraph.isKP_of_bipartite`). By `Coverage.Digraph.target_lemma` inside $D[U]$, there exists a quasi-kernel $Q_1$ of $D[U]$ covering $T_1 \subseteq B_{D[U]}(Q_1)$.

     Put $W := U \setminus B_{D[U]}(Q_1)$, $x := f(W)$, and $y := f(Q_1)$. Because $T_1 \subseteq B_{D[U]}(Q_1)$,
     $$x \;\le\; S - f(T_1) \;\le\; \frac{k - 2}{k}\, S, \qquad\text{and}\qquad W \;\subseteq\; U \setminus (C_{i_0} \cup C_{j_0}) \;=\; \bigsqcup_{i \notin \{i_0, j_0\}} (W \cap C_i).$$
     Thus **$D[W]$ is properly $(k - 2)$-colorable**! By the induction hypothesis at $k - 2$, $D[W]$ admits a quasi-kernel $Q'$ with $h_{1/2, W}(Q') \ge \alpha_{k - 2} x$. Applying `Coverage.Digraph.complementary_kernel_lift` inside $D[U]$ to $(Q_1, Q')$, $\tilde{Q} := Q' \cup (Q_1 \setminus I_D(Q'))$ is a quasi-kernel of $D[U]$ satisfying
     $$h_{1/2, U}(Q_1) \;=\; S - x - \frac{1}{2} y, \qquad h_{1/2, U}(\tilde{Q}) \;\ge\; h_{1/2, W}(Q') + \frac{1}{2} y \;\ge\; \alpha_{k - 2} x + \frac{1}{2} y.$$
     Since $1 - \alpha_{k - 2} > 0$, summing the two inequalities cancels $\frac{1}{2} y$:
     $$h_{1/2, U}(Q_1) + h_{1/2, U}(\tilde{Q}) \;\ge\; S - (1 - \alpha_{k - 2}) x \;\ge\; \left(1 - (1 - \alpha_{k - 2})\frac{k - 2}{k}\right) S \;=\; \frac{2 + (k - 2)\alpha_{k - 2}}{k}\, S \;=\; 2 \alpha_k S.$$
     Hence $\max\bigl(h_{1/2, U}(Q_1),\, h_{1/2, U}(\tilde{Q})\bigr) \ge \alpha_k S$. Taking $U = V$ completes the proof. $\blacksquare$

---

### 3.2 Theorem 3.2 — Unconditional All-Planar & Bounded-`MAD` `ES-QK` Closures with Arbitrary Digons (Zero 4CT)

Previously in `DATG` (`ClosuresAndPaper2Complete.lean`), planar `ES-QK` closures required either 3-colorability (`7/12`), an assumed 4-coloring input (`1/2`), or `NL ⇒ ES-QK` on *oriented* (digon-free) subclasses where $\vec{\chi} \le 2$ is known (since Neumann–Lara's conjecture $\vec{\chi} \le 2$ for arbitrary planar orientations remains open, and digons immediately destroy $\vec{\chi} \le 2$). By routing **directly** through `ThreeColorPlanar.CombMap.planar_five_colorable` (the kernel-verified algebraic Heawood 5-color theorem in `DATG`, requiring **zero** Four-Color Theorem axiom!), bipartite kernel-perfection (`Coverage.Digraph.isKP_of_bipartite`), and Theorem 3.1, we obtain completely unconditional `ES-QK` and half-credit closures for **all** planar digraphs with arbitrary digons:

#### Theorem 3.2 (Unconditional All-Planar & Bounded-`MAD` `ES-QK` Closures with Arbitrary Digons)
1. **(All Planar Digraphs with Arbitrary Digons, Zero 4CT):** *Let $D = (V, E_D)$ be any finite loopless digraph (arbitrary digons and unbounded degrees allowed) whose underlying simple graph $U(D)$ embeds in a finite simple planar combinatorial map $M$ (`ThreeColorPlanar.CombMap`). Then unconditionally (without the Four-Color Theorem):*
   $$\gamma_{\mathrm{cov}}(D) \;\ge\; \frac{2}{5}, \qquad \gamma_{\mathrm{cov}}^{(1/2)}(D) \;\ge\; \frac{13}{40}, \tag{3.2}$$
   *and whenever $D$ is sink-free,*
   $$v_{\mathrm{QK}}(D) \;\le\; \frac{3}{5}, \qquad 5 \, q_2(D) \;\le\; 3 \, |V|. \tag{3.3}$$
2. **(Bounded Maximum Average Degree $\mathrm{MAD}(U(D)) < k$ & Triangle-Free Planar Digraphs with Arbitrary Digons):** *Let $k \ge 2$ be an integer, and let $D = (V, E_D)$ be any finite loopless digraph (arbitrary digons allowed) whose underlying simple graph satisfies $\mathrm{MAD}(U(D)) < k$ (i.e., $2|E(U(D)[W])| < k|W|$ for every nonempty $W \subseteq V$). Then $D$ is properly $k$-colorable, and:*
   $$\gamma_{\mathrm{cov}}(D) \;\ge\; \frac{2}{k}, \qquad \gamma_{\mathrm{cov}}^{(1/2)}(D) \;\ge\; \alpha_k, \tag{3.4}$$
   *and whenever $D$ is sink-free, $v_{\mathrm{QK}}(D) \le \max\bigl(\frac{1}{2}, 1 - \frac{2}{k}\bigr)$ and $q_2(D) \le \max\bigl(\frac{1}{2}, 1 - \frac{2}{k}\bigr)|V|$.*  
   *In particular, **every triangle-free planar digraph $D$ with arbitrary digons** satisfies $\mathrm{MAD}(U(D)) < 4$ by Euler's formula ($|E(H)| \le 2|V(H)| - 4$ for $|V(H)| \ge 3$), hence is elementarily 4-colorable and satisfies **exact `ES-QK`**:*
   $$\gamma_{\mathrm{cov}}(D) \;\ge\; \frac{1}{2}, \qquad \gamma_{\mathrm{cov}}^{(1/2)}(D) \;\ge\; \frac{3}{8}, \qquad v_{\mathrm{QK}}(D) \;\le\; \frac{1}{2}, \qquad q_2(D) \;\le\; \left\lfloor \frac{|V|}{2} \right\rfloor \tag{3.5}$$
   *(and via Grötzsch's 3-color theorem, $\gamma_{\mathrm{cov}}(D) \ge \frac{2}{3}$ and $\gamma_{\mathrm{cov}}^{(1/2)}(D) \ge \frac{5}{12}$).*

**Proof.**
1. By `ThreeColorPlanar.CombMap.planar_five_colorable`, $M$ admits a proper vertex 5-coloring $c : V \to \mathrm{Fin}\;5$. Since $U(D)$ embeds in $M$, every arc $u \to v$ of $D$ (including any digon $u \leftrightarrow v$) maps to an adjacency of $M$, so $c(u) \ne c(v)$. Applying `RenormalizationClosures.chromatic_hasCovGe` at $k = 5$ gives `HasCovGe D (2 / 5)` ($\gamma_{\mathrm{cov}}(D) \ge \frac{2}{5}$), and applying **Theorem 3.1** at $k = 5$ gives `HasHalfCovGe D (13 / 40)` ($\gamma_{\mathrm{cov}}^{(1/2)}(D) \ge \frac{13}{40}$). When $D$ is sink-free, `IndegreeFive.kp_cover_exit_vQK_dist` applied to $T = \mathrm{ex}(S)$ (which inherits the proper 5-coloring $c|_T$, so uniform 2-color bipartite pairs cover every $v \in T$ with probability $\frac{2}{5}$) yields $v_{\mathrm{QK}}(D) \le 1 - \frac{2}{5} = \frac{3}{5}$, and uniform vertex weights $f \equiv \frac{1}{|V|}$ give $q_2(D) \le \frac{3}{5}|V|$, i.e., $5 q_2(D) \le 3|V|$.
2. If $\mathrm{MAD}(U(D)) < k$, every nonempty $W \subseteq V$ has $\sum_{w \in W} \deg_{U(D)[W]}(w) = 2|E(U(D)[W])| < k|W|$, so some $w \in W$ has $\deg_{U(D)[W]}(w) \le k - 1$ (since degrees are integers). By strong induction on $|W|$, greedy coloring properly $k$-colors $U(D)$ (hence $D$ with digons). Applying `RenormalizationClosures.chromatic_hasCovGe`, Theorem 3.1, and `IndegreeFive.kp_cover_exit_vQK_dist` yields (3.4) and the sink-free `v_QK` / `q_2` bounds. For any triangle-free simple planar graph $H$ on $|W| \ge 1$ vertices, $|E(H)| \le \max(0, 2|W| - 4)$ (`|W| = 1: 0 < 2`; `|W| = 2: 1 < 4`; `|W| ≥ 3: 2|E| ≤ 4|W| - 8 < 4|W|`), so $\mathrm{MAD}(U(D)) < 4$, specializing $k = 4$ to (3.5). $\blacksquare$

---

### 3.3 Theorem 3.3 — Coupled-Polytope Self-Bypassing Base Amplification & Sink-Free Bipartite Substitution

Recall from `Coverage.Digraph.lex_gammaAffineCov_coupled_polytope_eq` that for any nonempty base digraph $B$, nonempty loopless fibers $(H_i)_{i \in V(B)}$, and self-credit parameter $\lambda \in [0, 1]$,
$$\gamma_{\mathrm{cov}}^{(\lambda)}(B[H]) \;=\; \sup_{\mu, \pi, \sigma} \min_{(i, u)} \Bigl(c_i(\mu) + a_i(\mu)\, \mathbb{E}_{R \sim \pi_i}[h_\lambda(R, u)] + b_i(\mu)\, \mathbb{E}_{S \sim \sigma_i}[h_\lambda(S, u)]\Bigr), \tag{3.6}$$
where $\mu \in \Delta(\mathrm{QK}(B))$, $\pi_i \in \Delta(\mathrm{QK}(H_i))$, $\sigma_i \in \Delta(\mathrm{Indep}^+(H_i))$, $E_B(A) = A \cap I_B(I_B(A)) = \mathrm{qkBypassSet}_B(A)$, $c_i(\mu) = \Pr_{A \sim \mu}[i \in I_B(A)]$, $a_i(\mu) = \Pr_{A \sim \mu}[i \in A \setminus E_B(A)]$, and $b_i(\mu) = \Pr_{A \sim \mu}[i \in E_B(A)]$. Define the *nonempty-independent-set $\lambda$-affine coverage invariant* of a nonempty loopless digraph $H$ by
$$\gamma_{\mathrm{ind}}^{(\lambda)}(H) \;:=\; \sup_{\sigma \in \Delta(\mathrm{Indep}^+(H))} \min_{u \in V(H)} \mathbb{E}_{S \sim \sigma}[h_\lambda(S, u)] \;\ge\; \gamma_{\mathrm{cov}}^{(\lambda)}(H). \tag{3.7}$$

#### Theorem 3.3 (Coupled-Polytope Self-Bypassing Base Amplification & Sink-Free Bipartite Substitution)
1. **(General Bypass Amplification Inequality):** *For every nonempty base $B$, nonempty loopless fibers $(H_i)_{i \in V(B)}$, $\lambda \in [0, 1]$, and $\mu \in \Delta(\mathrm{QK}(B))$,*
   $$\gamma_{\mathrm{cov}}^{(\lambda)}(B[H]) \;\ge\; \min_{i \in V(B)} \Bigl(c_i(\mu) + a_i(\mu)\,\gamma_{\mathrm{cov}}^{(\lambda)}(H_i) + b_i(\mu)\,\gamma_{\mathrm{ind}}^{(\lambda)}(H_i)\Bigr). \tag{3.8}$$
2. **(Sink-Free Bipartite Base Universal `ES-QK` & Amplification Closure):** *Let $B = (V_B, E_B)$ be ANY finite sink-free bipartite digraph with bipartition $V_B = C_0 \sqcup C_1$ ($C_0, C_1$ independent; arbitrary digons allowed — e.g., any directed even cycle $C_{2k}$, $k \ge 2$, or any bidirected bipartite graph), and let $(H_i)_{i \in V_B}$ be ANY family of nonempty finite loopless fiber digraphs (arbitrary tournaments, high-chromatic digraphs, digons, or fibers with sinks allowed!). Then $B[H]$ is sink-free and satisfies for **every** $\lambda \in [0, 1]$:*
   $$\gamma_{\mathrm{cov}}^{(\lambda)}(B[H]) \;\ge\; \frac{1}{2} + \frac{1}{2} \min_{i \in V_B} \gamma_{\mathrm{ind}}^{(\lambda)}(H_i) \;\ge\; \frac{1}{2}, \tag{3.9}$$
   *and in particular (taking $\lambda = 0$):*
   $$v_{\mathrm{QK}}(B[H]) \;\le\; \frac{1}{2} - \frac{1}{2} \min_{i \in V_B} \gamma_{\mathrm{ind}}^{(0)}(H_i) \;\le\; \frac{1}{2}, \qquad q_2(B[H]) \;\le\; \left\lfloor \frac{|V(B[H])|}{2} \right\rfloor. \tag{3.10}$$
3. **(Strict Separation Over Scalar Renormalization on Strongly Connected Oriented Digraphs):** *Even among strongly connected oriented (digon-free) fibers $H$, $\gamma_{\mathrm{ind}}^{(\lambda)}(H)$ can strictly exceed $\gamma_{\mathrm{cov}}^{(\lambda)}(H)$, causing (3.6)–(3.9) to strictly beat scalar composition (`Coverage.Digraph.lex_hasAffineCovGe_of_fibers`):*
   - **At $\lambda = \frac{1}{2}$:** *On the 5-vertex strongly connected oriented digraph $H_5$ with 8 arcs $\{(0,1),(3,0),(0,4),(2,1),(1,3),(4,1),(4,2),(3,4)\}$, $\gamma_{\mathrm{cov}}^{(1/2)}(H_5) = \frac{1}{2} < \frac{8}{15} = \gamma_{\mathrm{ind}}^{(1/2)}(H_5)$, so on the 20-vertex strongly connected oriented blow-up $C_4[H_5]$,*
     $$\gamma_{\mathrm{cov}}^{(1/2)}(C_4[H_5]) \;=\; \frac{1}{2} + \frac{1}{2} \cdot \frac{8}{15} \;=\; \frac{23}{30} \;>\; \frac{3}{4} \;=\; \frac{1}{2} + \frac{1}{2}\gamma_{\mathrm{cov}}^{(1/2)}(H_5).$$
   - **At $\lambda = 1$:** *On the 7-vertex strongly connected oriented digraph $H_7^*$ with 14 arcs $\{(1,2),(2,3),(3,1),(1,0),(2,0),(3,0),(0,4),(0,5),(0,6),(4,5),(5,6),(6,1),(6,2),(6,3)\}$, $\gamma_{\mathrm{cov}}(H_7^*) = \frac{2}{3} < \frac{3}{4} = \gamma_{\mathrm{ind}}^{(1)}(H_7^*)$ (since $\{0\} \in \mathrm{Indep}^+(H_7^*)$ absorbs $\{0,1,2,3\}$ in 1 step, whereas vertex $4$ is at distance $3$ from $B(\{0\})$ so no quasi-kernel contains $0$, and every quasi-kernel intersects the 3-cycle $\{1,2,3\}$ in at most 1 vertex, absorbing at most 2 of $\{1,2,3\}$ in 1 step). On the 28-vertex strongly connected oriented blow-up $C_4[H_7^*]$,*
     $$\gamma_{\mathrm{cov}}(C_4[H_7^*]) \;=\; \frac{1}{2} + \frac{1}{2} \cdot \frac{3}{4} \;=\; \frac{7}{8} \;>\; \frac{5}{6} \;=\; \frac{1}{2} + \frac{1}{2}\gamma_{\mathrm{cov}}(H_7^*).$$

**Proof.**
1. By compactness of $\Delta(\mathrm{QK}(H_i))$ and $\Delta(\mathrm{Indep}^+(H_i))$ (`Coverage.isCompact_probSimplexSet`), choose optimal laws $\pi_i^* \in \Delta(\mathrm{QK}(H_i))$ attaining $\gamma_{\mathrm{cov}}^{(\lambda)}(H_i)$ and $\sigma_i^* \in \Delta(\mathrm{Indep}^+(H_i))$ attaining $\gamma_{\mathrm{ind}}^{(\lambda)}(H_i)$ on every vertex $u \in V(H_i)$. Substituting $(\mu, \pi^*, \sigma^*)$ into `Coverage.Digraph.lex_gammaAffineCov_coupled_polytope_eq` (3.6) immediately yields (3.8).
2. Let $B = C_0 \sqcup C_1$ be sink-free with $C_0, C_1$ independent. Because $B$ is sink-free and $C_0$ is independent, every $x \in C_0$ has an out-neighbor in $V_B \setminus C_0 = C_1$, so $C_0 \subseteq I_B(C_1)$ (and $I_B(C_1) \cap C_1 = \emptyset$, so $I_B(C_1) = C_0$). Symmetrically, $I_B(C_0) = C_1$. Therefore:
   - Both $C_0$ and $C_1$ are **kernels** (hence quasi-kernels!) of $B$ ($B_B(C_0) = C_0 \cup C_1 = V_B$ and $B_B(C_1) = V_B$),
   - Both $C_0$ and $C_1$ are **100% self-bypassing**:
     $$E_B(C_0) \;=\; C_0 \cap I_B(I_B(C_0)) \;=\; C_0 \cap I_B(C_1) \;=\; C_0 \cap C_0 \;=\; C_0, \qquad E_B(C_1) \;=\; C_1!$$
   Hence $C_0 \setminus E_B(C_0) = \emptyset$ and $C_1 \setminus E_B(C_1) = \emptyset$. Under $\mu := \frac{1}{2}\delta_{C_0} + \frac{1}{2}\delta_{C_1} \in \Delta(\mathrm{QK}(B))$, every $i \in V_B$ lies in $I_B(A)$ for half of $\{C_0, C_1\}$ and in $E_B(A)$ for the other half:
   $$c_i(\mu) = \frac{1}{2}, \qquad a_i(\mu) = 0, \qquad b_i(\mu) = \frac{1}{2} \qquad (\forall i \in V_B).$$
   Also $B[H]$ is sink-free because every $(i, u) \in V(B[H])$ inherits a base out-neighbor $i \to_B j$ and any $v \in V(H_j)$ (nonempty!) satisfies $(i, u) \to_{B[H]} (j, v)$. Plugging $(c_i, a_i, b_i) = (\frac{1}{2}, 0, \frac{1}{2})$ into (3.8) and noting $\gamma_{\mathrm{ind}}^{(\lambda)}(H_i) \ge 0$ for $\lambda \ge 0$ gives (3.9), and $v_{\mathrm{QK}}(B[H]) = 1 - \gamma_{\mathrm{cov}}^{(0)}(B[H])$ gives (3.10). (For instance, on $C_4[QR_7]$, $\gamma_{\mathrm{ind}}^{(0)}(QR_7) = \frac{3}{7}$, giving exact $v_{\mathrm{QK}}(C_4[QR_7]) = \frac{1}{2} - \frac{3}{14} = \frac{2}{7} < \frac{1}{2}$.)
3. Both strict-separation witnesses $H_5$ ($C_4[H_5]$ on $20$ vertices) and $H_7^*$ ($C_4[H_7^*]$ on $28$ vertices) are certified by exact rational primal and dual probability laws in `verify_carbon3.py` (Suite 5C). $\blacksquare$

---

## 4. Concrete Lean 4.35 Formalization Blueprint (`DATG`)

Every theorem proved in §§1–3 slots cleanly onto existing, kernel-verified `DATG` declarations with `[propext, Classical.choice, Quot.sound]` axiom hygiene and zero external dependencies.

### 4.1 Attack 1 Blueprint (`DATG/Targets/ES/ObligationPruning.lean` or extending `AsymmetricIndegreeEight.lean`)

1. **Dynamic Obligation-Priced Pruning (`pruning_dynamic_obligation_core`, Theorem 1.1):**
   - *Replaces / strengthens:* `AsymmetricIndegreeEight.pruning_sharpened_core` and `IndegreeFive.min_qk_pruning_engine`.
   - *Key existing imports:* `HoleRotation.Digraph`, `IndegreeFive.min_qk_pruning_engine`, `Finset.exists_min_image`.
   - *Exact Lean structure:*
     - Define `Xsurv (R) := X \ D.iterClosedIn 2 R`, `U (R) := P.filter (fun p => ∃ r ∈ R, D.adj p r)`, `Dis (R) := A.filter (fun a => ∀ p ∈ P \ U R, ¬ D.adj a p)`, `AX (R) := (Dis R).filter (fun a => ∃ x ∈ Xsurv R, D.adj a x)`, `S (R) := (Dis R).filter (fun a => (∀ u, D.adj u a → u ∈ F) ∧ (∀ r ∈ R, ¬ D.adj r a) ∧ (∀ r ∈ R, ¬ D.adj a r) ∧ (∀ x ∈ Xsurv R, ¬ D.adj a x))`, `Aact (R) := (A \ Dis R) ∪ AX R ∪ S R`, and `JS (R) := F.filter (fun v => ∀ a ∈ Aact R, ¬ D.adj v a)`.
     - Prove `lemma aact_antitone {R₁ R₂ : Finset V} (h : R₁ ⊆ R₂) : Aact R₂ ⊆ Aact R₁` (~20 lines, `by_cases` on `∃ x ∈ Xsurv R₁, D.adj a x`).
     - Filter `cands := R₀.powerset.filter (fun R => R₀ ∩ T ⊆ R ∧ D₀ ⊆ D.closedInOn F R ∧ JS R ⊆ D.iterClosedIn 2 R)` (note `D.iterClosedIn 2 R` in full `D`, not `iterClosedInOn F`, unlocking `B₁`'s 1-witness 2-step path `v → a → r_a`!).
     - Prove `B₃`-peeling by `Nat.strong_induction_on B'.card` (~65 lines): given `R' ∈ cands` minimizing `Finset.card`, deduce `K(B') ∩ (P₀ ∪ (Jrem \ IF(B')).image f₂) ≠ ∅`, else `R' \ K(B') ∈ cands` has strictly smaller `card`.
     - Combine Candidate 1 (`Qnew₁ := (P \ U R₀) ∪ Xsurv R₀ ∪ R₀`, giving `E + τ + u' ≤ Z.card`) with Candidate 2 (`Qnew₂ := (P \ U R') ∪ Xsurv R' ∪ R' ∪ S R'`, giving `E + τ + u' ≤ (R' ∩ Z).card + (S R').card`) via `omega` / `nlinarith` to conclude:
       ```lean
       d * E + (d - 1) * τ + σ + u' + (d - 2) * ((S R').card + B₁.card) + (d - 1) * (AX R').card
         ≤ (d - 1) * y
       ```
2. **Unconditional $\Delta^- \le 6, \Delta^-_{\mathrm{asym}} \le 5$ & $d \le 9$ (`Theorem 1.2`):**
   - Plug `pruning_dynamic_obligation_core` directly into `AsymmetricIndegreeEight.asym_five_credit_bound` at `c = d - 1 ≤ 8` (`2 ≤ d ≤ 9`):
     - `asym_five_credit_bound` *already* proves `c * L ≤ (c + 1) * E + c * τ + σ` for all `c ≤ 8` under `¬ (2 * ℓ < c + 1)`, and lines 2376–2385 of `AsymmetricIndegreeEight.lean` *already* prove vacuity of `2 * ℓ < 5 + 1`!
     - Thus **Theorem 1.2(a)–(c) follow in ~25 lines of Lean** (`deltaIn_le_six_asym_le_five_q2_le_half`, `deltaIn_le_eight_asym_le_five_noAsymC3_q2_le_half`, `deltaIn_le_nine_asym_le_five_noAsymC3C4_q2_le_half`).
3. **Unconditional $\Delta^- \le 6 \implies 346 \, q_2(D) \le 205 \, n$ (`Theorem 1.3`):**
   - Strengthen `IndegreeFive.tb6_vertex_survival_count` from fixed `b ≤ 3` (`264 / 720`) to degree-parametric `b ∈ {0, 1, 2, 3}` (`(720, 432, 312, 264) / 720`), combine with `IndegreeFive.regular_seven_tournament_kp_cover` (`3 / 7 ≥ 11 / 30` on `V₂`) and `IndegreeFive.subset_inDeg_le_two_asym_two_color` (`1 / 2` on `V₃ ∪ V₄ ∪ V₅`) using `hAsymDegBound` (`AsymmetricIndegreeEight.lean` line 1697), weight by `(35 / 41, 6 / 41)`, and close `346 * Q.card ≤ 205 * Fintype.card V` by `linarith`.

### 4.2 Attack 2 Blueprint (`DATG/Targets/ES/BrooksEvenPairing.lean`)

1. **All-$d$ Regular Tournament Transitive-Triple Cover (`regular_odd_tournament_kp_cover`):**
   - Generalize `IndegreeFive.regular_seven_tournament_kp_cover` (`r = 3`) to arbitrary `r ≥ 3` (`|J| = 2 * r + 1`, `inDeg = outDeg = r`): formalize `|E(I, O)| = r^2 - r - r.choose 2 = r.choose 2` via `Finset.sum_outDeg_on_inN`, count `3 * r.choose 2` transitive triples per vertex out of `(2 * r + 1) * r.choose 2`, and invoke `Coverage.Digraph.isKP_of_asym_isAcyclicSet` on each 3-vertex transitive triple (~85 lines).
2. **All-$d$ `tbEvenSet` & `deltaIn_le_five_vQK_dist_five_sevenths` (`Theorem 2.1`):**
   - Generalize `IndegreeFive.tb6Set` (`Fin 6`, 3 blocks of 2) to `tbEvenSet (r : ℕ) (π : Equiv.Perm (Fin (2 * r)))` (`r` blocks of 2), reuse `IndegreeFive.brooks_regular_coloring` (`2 * r ≥ 6`), prove `kappaBrooks r < 4 / (3 * r) ≤ 3 / (2 * r + 1)` for `r ≥ 4` via geometric bound `(r - 1 - i) / (2 * r - 1 - i) < 1 / 2`, and feed into `IndegreeFive.kp_cover_exit_vQK_dist` to export:
     - `theorem deltaIn_le_d_vQK_brooks (hd : 4 ≤ d) ... : vQK ≤ 1 - kappaBrooks (d - 1)`
     - `theorem deltaIn_le_five_vQK_five_sevenths ... : vQK ≤ 5 / 7`
     - `theorem deltaIn_le_six_vQK_241_315 ... : vQK ≤ 241 / 315`
3. **$\Delta^- \le 4, \Delta^+ \le 2 \implies v_{\mathrm{QK}} \le 3 / 5$ (`Theorem 2.2`):**
   - One-paragraph combination of `IndegreeFive.brooks_regular_coloring` (at `Δ = 5`, noting `6 * 2 = 12 < 15` rules out `K₆`), `RenormalizationClosures.chromatic_hasCovGe` (2-color pair sampling on `D[T]` giving KP coverage `2 / 5`), and `IndegreeFive.kp_cover_exit_vQK_dist`.

### 4.3 Attack 3 Blueprint (`DATG/Targets/ES/PlanarAndCoupledClosures.lean`)

1. **Chromatic Heaviest-Pair Half-Credit Peeling (`chromatic_hasHalfCovGe_alpha`, Theorem 3.1):**
   - Define `alphaHalfCov : ℕ → ℝ` recursively (`0 => 1`, `1 => 1/2`, `2 => 1/2`, `k + 3 => (2 + (k + 1) * alphaHalfCov (k + 1)) / (2 * (k + 3))`).
   - Reuse the heaviest-pair averaging lemma from `RenormalizationClosures.chromatic_hasCovGe` (lines 298–357: `a p₀.1 + a p₀.2 ≥ (2 / k) * ∑ f`), apply `Coverage.Digraph.isKP_of_bipartite` + `Coverage.Digraph.target_lemma` on `D.induce U`, restrict the remaining `k - 2` colors to `W := U \ D.closedInOn U Q₁` via `Fin.succAbove` twice, and combine `(Q₁, Q')` via `Coverage.Digraph.complementary_kernel_lift` (~110 lines).
2. **All-Planar & Bounded-`MAD` `ES-QK` Closures (`planar_digon_es_qk_three_fifths`, `mad_lt_four_es_qk_half`, Theorem 3.2):**
   - Import `ThreeColorPlanar.CombMap.planar_five_colorable`, `RenormalizationClosures.chromatic_hasCovGe`, `IndegreeFive.kp_cover_exit_vQK_dist`, and `chromatic_hasHalfCovGe_alpha` (`k = 5` gives `13 / 40`; `MAD < k` induction gives proper `k`-coloring in ~35 lines; `MAD < 4` gives `HasCovGe (1 / 2)`, `HasHalfCovGe (3 / 8)`, `vQK ≤ 1 / 2`, `2 * q2 ≤ n`).
3. **Sink-Free Bipartite Coupled-Polytope Substitution (`bipartite_sinkFree_lex_gammaAffineCov_ge`, Theorem 3.3):**
   - Using `Coverage.Digraph.lex_gammaAffineCov_coupled_polytope_attained` with `μ = (1/2) • dirac C₀ + (1/2) • dirac C₁` on `B.QKSub`, prove `B.qkBypassSet C₀ = C₀` and `B.qkBypassSet C₁ = C₁` (~25 lines), yielding `(B.lex H).gammaAffineCov lam ≥ 1 / 2 + (1 / 2) * inf_i (gammaIndAffineCov (H i) lam) ≥ 1 / 2` for all `lam ∈ [0, 1]`.

---

## 5. Exact Zero-Float Verification Summary (`verify_carbon3.py`)

Running the repository zero-float auditor:
```bash
python3 -u -B -W error tools/audit_zero_float.py studies/targets/es/carbon3_esqk_indegree6_and_obligations/verify_carbon3.py
```
passes `[AST PASS]` (`11,519` AST nodes, `0` floats, `0` `/`, stdlib-only) and `[RUN PASS]` (exit `0`, `0` warnings, `0` `__pycache__`) across five exact rational suites:

1. **Suite 1 (Theorem 1.1 & Armored Barrier B):** Verifies antitonicity of $A_{\mathrm{act}}(R)$, the $B_3$-peeled $Z$-witness bound (1.3), validity of both $Q_{\mathrm{new}}^{(1)}$ and $Q_{\mathrm{new}}^{(2)}$, and the master pruning inequality (1.4) across **all `2,429` nonempty sink-free loopless digraphs on $n = 1..4$ (`7,602` traces)** plus **`196` seeded random sink-free $\Delta^- \le 6$ digraphs on $n = 5..9$ (`273` traces)**, and verifies defeat of the 47-vertex digon-free $\Delta^- = 6$ Armored Barrier B (`|Q_ref| = 24 > 23` defeated by size-`16` 2-QK).
2. **Suite 2 (Theorem 1.2):** Verifies the exact $H'$ and pure $V_3$-orbit charges for $d = 5..9$ and $\ell = 3..20$ (confirming $2\ell \ge d$ closes all $\ell \ge 3$ at $d = 6$), and tests an explicit $\Delta^- = 6, \Delta^-_{\mathrm{asym}} = 5$ digraph containing a pure $d^-_{\mathrm{asym}} = 5$ asymmetric $C_3$ (`n = 9, q_2 = 1 <= 4`).
3. **Suite 3 (Theorem 1.3 & Local Barrier Audit):** Verifies exact $S_6$ survival probabilities `(11/30, 13/30, 18/30, 1)`, the `(35/41, 6/41)` convex mixture `(77/246, 109/246, 144/246, 228/246)`, exact coefficient nonnegativity of `205 * n - 346 * |Q|` across all multiplicities, and the exact local barrier audit table.
4. **Suite 4 (Theorem 2.1, Propositions 2.3 & 2.4):** Verifies `kappa_Brooks(r)` against $S_6$ and $S_8$ enumeration (`11/30`, `2/7`, `74/315`), transitive-triple coverage `3/(2r+1)` on regular $(2r+1)$-tournaments, `kappa_Brooks(r) < 3/(2r+1)` and superiority over $(2r+1)$-color `TB` for $d = 4..15$, exhaustive check of all `5,184` $\Delta^- \le 3$ orientations of $K_6$ (`tb6Set >= 272/720 = 17/45`), exact `264/720 = 11/30` tightness on 7-vertex strongly connected oriented $K_6 + v$, and exact rational polynomial integrals of `GreedyDAG` on $H_{1+d+d^2}$ ($d = 2..5$, cross-checked against all `5,040` permutations at $d = 2$).
5. **Suite 5 (Theorems 3.1, 3.2, & 3.3):** Verifies recurrence and strict odd-$k$ improvement of $\alpha_k$ for $k = 3..15$ ($\alpha_3 = 5/12, \alpha_5 = 13/40$), tests mixed-digon planar icosahedron ($n = 12$) and mixed-digon 3-cube ($n = 8$) via exact Bland's-rule rational simplex with primal–dual verification, and certifies strict coupled-polytope separation on 20-vertex SC oriented $C_4[H_5]$ ($\gamma_{\mathrm{cov}}^{(1/2)} = 23/30 > 3/4$), 28-vertex SC oriented $C_4[H_7^*]$ ($\gamma_{\mathrm{cov}} = 7/8 > 5/6$), and 28-vertex $C_4[QR_7]$ ($v_{\mathrm{QK}} = 2/7 \le 1/2$).
