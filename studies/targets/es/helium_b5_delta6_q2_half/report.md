# Helium B5 · Exact $\Delta^- \le 6 \Rightarrow q_2(D) \le \lfloor n/2 \rfloor$ Dissection, Sharpened Pruning, Barriers, and Asymmetric-Indegree-5 Closure

Directed Arithmetic Tensor Geometry · Erdős–Székely target · 27 December 2026

> **Scope and honesty summary.** Full exact $\Delta^-(D) \le 6 \Rightarrow q_2(D) \le \lfloor n/2 \rfloor$ remains **genuinely open** here. We do **not** prove the full $\Delta^- \le 6$ theorem and we do **not** find a counterexample to it. Instead, we:
> 1. **Prove (Theorem 1)** three strict, Lean-4.35-ready strengthenings of Astra #116's minimum-QK pruning lemma for all $d \ge 2$ (dual disabled-set cap $|\mathrm{Dis}(R)| \le \min(\delta + u, du)$, unweakened $(d-1)u$ combination, and a monotone full-degree $A$-swap $S(R')$).
> 2. **Pinpoint and witness all four exact obstructions** where Astra #116's $\Delta^- \le 5$ proof breaks at $\Delta^- = 6$ (including a 5-vertex regular oriented $V_3$-circulant $C_5(1,2)[w=3]$ and a 16-vertex 3-in-regular digon-free $C_3$-free digraph $G_{16}$ with an unavoidable 2-color hole).
> 3. **Prove (Theorem 2)** exact $q_2(D) \le \lfloor n/2 \rfloor$ for a **strictly wider exact $\Delta^- \le d$ class**: every finite loopless sink-free digraph with $\Delta^-(D) \le d \le 8$, $\Delta^-_{\mathrm{asym}}(D) \le 5$, and no directed cycle of length $< \lceil (d+1)/2 \rceil$ in $D^{\mathrm{asym}}$ on vertices of asymmetric indegree $5$ (in particular, $\Delta^-(D) \le 6$ or $7$ with $\Delta^-_{\mathrm{asym}}(D) \le 5$ and no pure asymmetric $C_3$, and $\Delta^-(D) \le 8$ with $\Delta^-_{\mathrm{asym}}(D) \le 5$ and no pure asymmetric $C_3$ or $C_4$).
> 4. **Prove (Corollary 2.1)** that any minimum-QK counterexample with $\Delta^-(D) \le 6$ and $\Delta^-_{\mathrm{asym}}(D) \le 5$ must satisfy $\delta \ge 5$, and if $H' = \emptyset$ with no pure $V_3$-cycles of length $\ge 4$ then at least $7$ pure $V_3$-triangles must each miss a vertex under $R_0$.
> 5. **Identify and prove the $\Delta^- \le 2$ case** of the uniform half-credit sub-conjecture $\max_{R_0 \in \mathcal{QK}(G)}(|R_0| + 2|I_G(R_0)|) \ge |V(G)|$ (digons and sinks allowed), and record exact evidence that it remains open at $\Delta^- \le 3$ (the exact $V_2$ slice of $\Delta^- = 6$).

All results are accompanied by the pure-stdlib zero-float verifier [verify_b5.py](file:///C:/Users/briel/code/datg/studies/targets/es/helium_b5_delta6_q2_half/verify_b5.py). No `.lean` file or other directory was modified, and no new Lean proof was compiled.

## Conventions

Let $D$ be a finite loopless digraph of order $n$; opposite arcs (digons $u \leftrightarrow v$) are allowed and outdegree $\Delta^+$ is completely unbounded unless stated otherwise. Write $I_D(U) = \{x : \exists u \in U,\; x \to u\}$, $B_D(U) = U \cup I_D(U)$, $B_D^2 = B_D \circ B_D$, $d^-_D(v) = |I_D(v)|$, and let $D^{\mathrm{asym}}$ retain only arcs $u \to v$ with $v \not\to u$, with $d^-_{\mathrm{asym}}(v) = |I_{D^{\mathrm{asym}}}(v)|$. A 2-quasi-kernel (2-QK) is an independent set $Q$ with $B_D^2(Q) = V$. We follow the minimum-QK decomposition of [Astra #116](file:///C:/Users/briel/code/datg/studies/targets/es/astra116_universal_linear_es_qk/report.md) and [IndegreeFive.lean](file:///C:/Users/briel/code/datg/DATG/Targets/ES/IndegreeFive.lean):

- Fix a minimum-cardinality 2-QK $Q$ of a sink-free $D$ with $\Delta^-(D) \le d$.
- Set $A = I_D(Q)$, $F = V \setminus B_D(Q)$, choose an inclusion-minimal $P \subseteq Q$ with $I_D(P) = A$, and set $X = Q \setminus P$, $\delta = |A| - |P| \ge 0$.
- Assign each $x \in X$ one exit $e(x) \in F$ (possible since $X$ sends no arcs to $A \cup Q$ and $D$ is sink-free). Let $w(v) = |e^{-1}(v)|$, $T = \{v \in F : w(v) > 0\}$, $Z = F \setminus T$, $V_i = \{v \in F : w(v) = i\}$, $T_{\ge 2} = \bigcup_{i \ge 2} V_i$, $y = |Z| + \delta$, and $L = \sum_{v \in T} (w(v) - 1)$.
- Exact identity: $n - 2|Q| = y - L$, so $2q_2(D) \le n \iff y \ge L$.
- Every heavy vertex $v \in T_{\ge 2}$ has at least one in-neighbor in $P$ ("One extra predecessor"), so at $d = 6$: $w(v) \in \{2, 3, 4, 5\}$ and $d^-_F(v) \le 5 - w(v)$ (giving $d^-_F \le 3, 2, 1, 0$ on $V_2, V_3, V_4, V_5$).

## 1. Theorem 1 — Sharpened Minimum-QK Pruning Lemma (PROVED, all $d \ge 2$)

**Theorem 1.** Let $D$ be a finite loopless sink-free digraph with $\Delta^-(D) \le d$ ($d \ge 2$), decomposed as above. Fix any 2-QK $R_0$ of $D[F]$, and put $D_0 = T \cap B_F(R_0)$, $E = \sum_{v \in D_0}(w(v) - 1)$, $\tau = |T \cap I_F(R_0)|$, $\sigma = |T \cap I_F(R_0 \cap T)|$, and $X_{T \setminus D_0} = \{x \in X : e(x) \notin D_0\}$. For any $R \subseteq R_0$, define:
$$U(R) = P \cap I_D(R),\qquad \mathrm{Dis}(R) = \{a \in A : \forall p \in P \setminus U(R),\; a \not\to p\},\qquad u = |U(R)|.$$
Set
$$S_0 = \{a \in \mathrm{Dis}(R_0) : |I_F(a)| = d,\; O_D(a) \cap R_0 = \emptyset,\; I_F(a) \cap R_0 = \emptyset,\; O_D(a) \cap X_{T \setminus D_0} = \emptyset\},$$
and for $R \subseteq R_0$, put $S(R) = S_0 \cap \mathrm{Dis}(R)$ and
$$J_S(R) = \{v \in F : \forall a \in (A \setminus \mathrm{Dis}(R)) \cup S_0,\; v \not\to a\}.$$
Choose an inclusion-minimal $R' \subseteq R_0$ satisfying $R_0 \cap T \subseteq R'$, $D_0 \subseteq B_F(R')$, and $J_S(R') \subseteq B_F^2(R')$, and write $u' = |U(R')|$, $s' = |S(R')|$. Then:

1. **(Dual disabled-set cap):** $|\mathrm{Dis}(R')| \le \min(\delta + u',\; d u')$.
2. **(Zero-removal collapse):** If $u' = 0$, then $\mathrm{Dis}(R') = \emptyset$, $s' = 0$, $J_S(R') = \emptyset$, and $E = \sigma = 0$. In particular, $E > 0 \implies u' \ge 1$.
3. **(Monotone full-degree $A$-swap):**
   $$E + \tau + u' \le |R' \cap Z| + s' \le |Z| + s', \qquad |R' \cap Z| \le \tau - \sigma + d(|\mathrm{Dis}(R')| - s'),$$
   $$E + \sigma + (d - 1)s' \le d|\mathrm{Dis}(R')| - u' \le \min\bigl(d\delta + (d - 1)u',\; (d^2 - 1)u'\bigr).$$
4. **(Unweakened linear combinations — keeping $(d-1)u'$ instead of weakening to $du'$):**
   $$dE + (d - 1)\tau + \sigma \le (d - 1)y + \delta = (d - 1)|Z| + d\delta,$$
   $$(d + 1)E + d\tau + \sigma + u' \le d y + s'.$$
   Applying the same construction with $S_0$ replaced by $\emptyset$ gives Astra #116's $E + \tau + u \le |Z|$ and hence the unweakened $(d+1)E + d\tau + \sigma + u \le d y$ (strictly sharpening Astra #116's eq. (3) by $+u$, and $+1$ whenever $E > 0$).

*Proof.* (1) Every $a \in \mathrm{Dis}(R') \subseteq A = I_D(P)$ has no out-neighbor in $P \setminus U(R')$, hence has at least one out-neighbor in $U(R')$. Thus $\mathrm{Dis}(R') \subseteq \bigcup_{p \in U(R')} I_D(p)$, giving $|\mathrm{Dis}(R')| \le d u'$. The bound $|\mathrm{Dis}(R')| \le \delta + u'$ follows from injective private predecessors of $P \setminus U(R')$ inside $A \setminus \mathrm{Dis}(R')$.

(2) If $u' = 0$, then (1) gives $\mathrm{Dis}(R') = \emptyset$, so $s' = 0$, $(A \setminus \mathrm{Dis}(R')) \cup S_0 \supseteq A$, and since every $v \in F$ exits to $A$, $J_S(R') = \emptyset$. Minimality of $R'$ leaves $|R' \cap Z| \le \tau - \sigma$, while $E + \tau \le |R' \cap Z|$ gives $E + \sigma \le 0$, so $E = \sigma = 0$.

(3) Since $R_1 \subseteq R_2$ implies $U(R_1) \subseteq U(R_2)$, $\mathrm{Dis}(R_1) \subseteq \mathrm{Dis}(R_2)$, and $A \setminus \mathrm{Dis}(R_2) \subseteq A \setminus \mathrm{Dis}(R_1)$, and $S_0$ is independent of $R$, the set $J_S(R)$ is monotone: $R_1 \subseteq R_2 \implies J_S(R_1) \subseteq J_S(R_2)$. Note that $R_0$ qualifies for the minimization since $J_S(R_0) \subseteq F = B_F^2(R_0)$. Keeping $R_0 \cap T$, one selected zero-weight endpoint per vertex of $(T \cap I_F(R_0)) \setminus I_F(R_0 \cap T)$ (at most $\tau - \sigma$), and one endpoint in $R'$ of a length-$\le 2$ path in $F$ per vertex of $J_S(R')$ preserves all three conditions by monotonicity of $J_S$. Every $v \in J_S(R')$ exits to some $a \in \mathrm{Dis}(R') \setminus S_0 = \mathrm{Dis}(R') \setminus S(R')$, giving $|J_S(R')| \le d(|\mathrm{Dis}(R')| - s')$ and hence $|R' \cap Z| \le \tau - \sigma + d(|\mathrm{Dis}(R')| - s')$.

Now form $Q_{\mathrm{new}} = (P \setminus U(R')) \cup (X \setminus B_D^2(R')) \cup R' \cup S(R')$. Every $a \in S(R')$ has $|I_F(a)| = d$ and $d^-_D(a) \le d$, so $I_D(a) \subseteq F$, meaning $a$ receives no arcs from $A$, $P$, or $X$; thus $S(R')$ is independent and receives no arcs from $(P \setminus U(R')) \cup (X \setminus B_D^2(R'))$. By definition of $\mathrm{Dis}(R')$, $S(R')$ sends no arcs to $P \setminus U(R')$. By definition of $S_0$ and $R' \subseteq R_0$, $S(R')$ has no arcs in either direction to $R'$. Since $D_0 \subseteq B_F(R')$, every $x \in X$ with $e(x) \in D_0$ lies in $B_D^2(R')$, so $X \setminus B_D^2(R') \subseteq X_{T \setminus D_0}$, and by $S_0$ no $a \in S(R')$ sends an arc to $X \setminus B_D^2(R')$. The remaining pairs are independent as in Astra #116 §1. For coverage: $U(R') \subseteq I_D(R')$, removed $X$-vertices lie in $B_D^2(R')$, every $a \in A$ either reaches $P \setminus U(R')$ or lies in $\mathrm{Dis}(R')$ (wait: an $a \in \mathrm{Dis}(R')$ has no arc to $P \setminus U(R')$ and reaches $U(R') \subseteq I_D(R')$, hence $a \in B_D^2(R')$!), every $v \in F \setminus J_S(R')$ exits to $(A \setminus \mathrm{Dis}(R')) \cup S_0 = (A \setminus \mathrm{Dis}(R')) \cup S(R')$ and thus reaches $(P \setminus U(R')) \cup S(R')$ within $2$ steps (note $a \in S_0 \setminus \mathrm{Dis}(R')$ already exits to $P \setminus U(R')$), and every $v \in J_S(R')$ lies in $B_F^2(R')$. Thus $Q_{\mathrm{new}}$ is a 2-QK. Since at least $w(D_0) = E + \tau + |R' \cap T|$ members of $X$ and $u'$ members of $P$ were removed, minimality of $Q$ gives $E + \tau + u' \le |R' \cap Z| + s'$. Substituting the upper bound on $|R' \cap Z|$ gives $E + \sigma + (d-1)s' \le d|\mathrm{Dis}(R')| - u'$, and applying (1) finishes (3).

(4) Multiply $E + \tau + u' - s' \le |Z|$ by $(d - 1)$ and add to $E + \sigma + (d - 1)s' \le d\delta + (d - 1)u'$: both $(d - 1)u'$ and $(d - 1)s'$ cancel, yielding $dE + (d - 1)\tau + \sigma \le (d - 1)|Z| + d\delta = (d - 1)y + \delta$. Multiply $E + \tau + u' - s' \le |Z|$ by $d$ and add instead: $d\delta$ and $(d - 1)u'$ cancel, yielding $(d + 1)E + d\tau + \sigma + u' \le d y + s'$. Setting $S_0 = \emptyset$ sets $s' = 0$. $\square$

*Note on a potential bug avoided:* In the $A$-swap, if one omitted $I_F(a) \cap R_0 = \emptyset$ from $S_0$, a vertex $r' \in R'$ could send an arc to $a \in S(R')$, breaking independence of $Q_{\mathrm{new}}$. Keeping $I_F(a) \cap R_0 = \emptyset$ makes $S_0$ constant and $Q_{\mathrm{new}}$ unconditionally independent. (When $r' \in I_F(a) \cap (R' \cap Z)$ is unnecessary for covering $D_0$ or $J_S$, one can drop $r'$ too, as in the explicit $n = 13$ witness in `verify_b5.py`.)

*Lean 4.35 formalizability:* **10/10** (~45–60 lines extending `pruning_from_decomp` in `IndegreeFive.lean`).

## 2. Exact Dissection: All Four Obstructions Where Astra #116 Stops at $\Delta^- = 6$

At $d = 6$, Astra #116's eq. (3) is $7E + 6\tau + \sigma \le 6y$, and Theorem 1's unweakened bound is $6E + 5\tau + \sigma \le 5|Z| + 6\delta = 5y + \delta$ (plus $7E + 6\tau + \sigma + u \le 6y$). Four distinct exact barriers block Astra #116's proof scheme at $d = 6$:

| Barrier | Graph / Class | $d^-_F$ | $(E, \tau, \sigma, L)$ | $7E+6\tau+\sigma - 6L$ | $6E+5\tau+\sigma - 5L$ | Asym. $y/L$ allowed by Thm 1 |
|---|---|---:|---|---:|---:|---:|
| **A** | Pure $V_3$-triangle $C_3[w=3]$ | $1$ | $(4, 1, 1, 6)$ | **$-1$** | $0$ (tight) | $35/36$ |
| **B** | Pure $V_4$-triangle $C_3[w=4]$ | $1$ | $(6, 1, 1, 9)$ | **$-5$** | **$-3$** | $49/54$ |
| **C** | Regular oriented $V_3$-circulant $C_5(1,2)[w=3]$ | $2$ | $(6, 2, 2, 10)$ | **$-4$** | **$-2$** | $14/15$ |
| **D** | $V_2$ 2-color hole count ($d^-_F \le 3$) | $3$ | $QR_7$: $|R|=3,|B|=3,h=1$ | $h/|R| = 1/3 > 1/6$ | $h/|R| = 1/3 > 1/5$ | N/A (see below) |

### 2.1 Barriers A, B, C kill Theorem 1 numerically — yet die to $A$-swaps in real $\Delta^- \le 6$ digraphs

All three barriers admit parameter tuples $(k, \delta, u, |Z|)$ satisfying **every** inequality of Theorem 1 (including $|\mathrm{Dis}| \le \min(\delta + u, 6u)$ and $u \ge 1$) with $y = |Z| + \delta < L$:
- **Barrier A ($k = 7$ copies of $C_3[w=3]$):** $\delta = 5, u = 1, |Z| = 36 \implies y = 41 < 42 = L$.
- **Barrier B ($k = 5$ copies of $C_3[w=4]$):** $\delta = 5, u = 1, |Z| = 36 \implies y = 41 < 45 = L$.
- **Barrier C ($k = 10$ copies of $C_5(1,2)[w=3]$):** $\delta = 13, u = 3, |Z| = 83 \implies y = 96 < 100 = L$. (Note $u = 1$ is **ruled out** here by our new dual cap $|\mathrm{Dis}| \le 6u = 6 < 14$!)

Barrier C is especially revealing: $C_5(1,2)$ has **no** $V_2$, **no** $V_4$, **no** $V_5$, and **no** $Z$ vertices, is oriented and 2-in/2-out regular in $F$ ($d^-_D = 6$ for every vertex), and **every** 2-QK of $C_5(1,2)$ is a singleton $\{v\}$ giving $(E, \tau, \sigma, L) = (6, 2, 2, 10)$. Thus even deleting all $C_3$-triangles from $V_3 \cup V_4$ does **not** rescue Theorem 1 on $V_3$ when $d^-_F(V_3) = 2$ (though $C_5(1,2)$ does still contain directed $C_3$s: $0 \to 1 \to 3 \to 0$).

In [verify_b5.py](file:///C:/Users/briel/code/datg/studies/targets/es/helium_b5_delta6_q2_half/verify_b5.py), we realize all three parameter tuples as **100%-legal** loopless, sink-free, digon-free digraphs with $\Delta^-(D) = 6$ and a valid 2-QK $Q$ satisfying $|Q| > n/2$:
- Barrier A realization: $n = 169$, $|Q| = 85$ ($2|Q| - n = +1$), defeated by explicit 2-QK $Q_A$ of size **$20$**.
- Barrier B realization: $n = 124$, $|Q| = 64$ ($2|Q| - n = +4$), defeated by explicit 2-QK $Q_B$ of size **$13$**.
- Barrier C realization: $n = 402$, $|Q| = 203$ ($2|Q| - n = +4$), defeated by explicit 2-QK $Q_C$ of size **$46$**.

In every realization, inserting $\mathrm{Dis}(R')$ (size $6$ or $16$) into $Q_{\mathrm{new}}$ replaces $|Z| = 36$ or $83$ vertices, and even when $\mathrm{Dis}(R')$ sends arcs into all of $X$, the uncovered vertices of $T \setminus D_0$ are covered via $A_1 \cup R'$ at cost far below $|X_{T \setminus D_0}|$. This isolates the exact missing mechanism for full $\Delta^- \le 6$: **an $A$-layer replacement inequality that charges $O(|M|)$ in $A$ rather than $6|\mathrm{Dis}(R')|$ in $Z$ when $\mathrm{Dis}(R')$ blocks $X$.**

### 2.2 Barrier D — Breakdown of the 2-color hole-rotation lemma at $d^-_F \le 3$

For $V_2$ at $d = 6$ we have $d^-_F(v) \le 3$. Astra #116's eq. (9) argument needs $h \le |R|/6$ (for $7E + 6\tau + \sigma \ge 6L$) or $h \le |R|/5$ (for $6E + 5\tau + \sigma \ge 5L$). All three witnesses below are verified exactly in [verify_b5.py](file:///C:/Users/briel/code/datg/studies/targets/es/helium_b5_delta6_q2_half/verify_b5.py) (maximizing $|R|$ acyclic first, then $|B|$ acyclic in $V \setminus R$, leaving $h = |V| - |R| - |B|$ holes):

1. **$QR_7$ ($n = 7$, oriented 3-regular, has $C_3$):** $|R| = 3, |B| = 3, h = 1$ ($h/|R| = 1/3 > 1/5 > 1/6$).
   - Yet **every** 2-QK of $QR_7$ is a singleton $\{v\}$ with $|B_1| = 4, |I_1| = 3, \sigma = 3$, achieving $7E + 6\tau + \sigma = 49 = 7n$ and $|R_0| + 2|I_1| = 7 = n$.
2. **$G_8$ ($n = 8$, oriented $\Delta^- = 3$, has $C_3$):** adjacency lists `[[2,5], [0,6,7], [3,4], [0,1,5,6], [0,1,3,7], [1,2,4,6], [2,4,7], [3,5]]`. Exact $|R| = 5, |B| = 2, h = 1$ ($h/|R| = 1/5$, which fails $h \le |R|/6$ and ties $h \le |R|/5$).
3. **$G_{16}$ ($n = 16$, oriented 3-in-regular with $d^+ \in \{2,3,4\}$, digon-free, directed-$C_3$-free!):** vertices $\{0,\dots,3\}$ form a $C_4$ ($i \to i+1 \bmod 4$); three layers $L_k = \{4k,\dots,4k+3\}$ ($k = 1,2,3$) with $i \to 4 + (i+d)\bmod 4$, $4+i \to 8 + (i+d)\bmod 4$, $8+i \to 12 + (i+d)\bmod 4$ ($d \in \{0,1,2\}$), and $12+i \to \{i, (i+1)\bmod 4\}$.
   - Exact $d^- = 3$ everywhere, no $C_2$, no directed $C_3$.
   - Exact max $|R| = 12$ (checked over all $(k, k-1)$ exchanges with $R = \{4,\dots,15\}$), and for every size-12 acyclic set $V \setminus R$ contains a cycle, so max $|B| = 3$ and **$h = 1$**.
   - Thus $h = 0$ fails **even for digon-free, directed-$C_3$-free, 3-in-regular digraphs**, though $h/|R| = 1/12 \le 1/6$! (Also $\{0,2,8,9,10,11\}$ is a 1-dominating kernel of $G_{16}$ giving $r + 2t = 26 > 16$.)

*(Honesty note on $G_{16}$: in an earlier unverified mental draft we wrote "3-regular"; `verify_b5.py` asserted out-degrees and caught $d^+ \in \{2, 3, 4\}$, which is fixed and asserted in `verify_b5.py`.)*

## 3. Theorem 2 — Exact $q_2(D) \le \lfloor n/2 \rfloor$ at $\Delta^-(D) \le d \le 8$ with $\Delta^-_{\mathrm{asym}}(D) \le 5$ (PROVED)

**Theorem 2.** Let $d \in \{5, 6, 7, 8\}$ and let $D$ be a finite loopless sink-free digraph of order $n$ (outdegree unbounded, digons allowed) such that:
1. $\Delta^-(D) \le d$,
2. $\Delta^-_{\mathrm{asym}}(D) \le 5$ (equivalently, when $d = 6$, every vertex of indegree $6$ lies in at least one digon), and
3. $D^{\mathrm{asym}}$ contains no directed cycle of length $\ell$ with $2\ell < d + 1$ whose vertices all satisfy $d^-_{\mathrm{asym}}(v) = 5$ (in particular: no restriction at $d = 5$; no pure asymmetric $C_3$ at $d \in \{6, 7\}$; no pure asymmetric $C_3$ or $C_4$ at $d = 8$).

Then **$q_2(D) \le \lfloor n/2 \rfloor$**.

*Proof.* Fix a minimum-cardinality 2-QK $Q$ of $D$ and decompose $V = P \sqcup X \sqcup A \sqcup Z \sqcup T$ as above. For every heavy vertex $v \in T_{\ge 2}$ ($w(v) \ge 2$), the extra-predecessor exchange gives $|I_D(v) \cap P| \ge 1$, and by definition $|I_D(v) \cap X| \ge w(v)$. Since $v \in F = V \setminus B_D(Q)$, $v$ sends no arcs to $Q = P \sqcup X$, so every arc from $P \cup X$ to $v$ lies in $D^{\mathrm{asym}}$. Since $H_* = D^{\mathrm{asym}}[T_{\ge 2}]$ is disjoint from $P \cup X$, we have
$$I_{H_*}(v) \subseteq I_{D^{\mathrm{asym}}}(v) \setminus (P \cup X) \implies d^-_{H_*}(v) \le d^-_{\mathrm{asym}}(v) - 1 - w(v) \le 4 - w(v).$$
Thus $V_i = \emptyset$ for $i \ge 5$, and $(V_2, V_3, V_4)$ satisfy $d^-_{H_*} \le (2, 1, 0)$ respectively — the exact same indegree structure as Astra #116 §3!

Remove all pure directed cycles contained in $V_3$ inside $H_*$. Every vertex $v$ on such a cycle satisfies $d^-_{\mathrm{asym}}(v) \ge 1 + w(v) + d^-_{H_*}(v) = 1 + 3 + 1 = 5$, hence $d^-_{\mathrm{asym}}(v) = 5$, so by hypothesis (3) every removed cycle has length $\ell$ satisfying $2\ell \ge d + 1$ (and $\ell \ge 3$ since $H_*$ is oriented). Let $W$ be the remaining vertices of $V_3$, $r = |W|$, and $H' = H_*[V_2 \cup W \cup V_4]$.

Form $G$ on $V_2$ by contracting positive-length paths in $H'$ with all internal vertices in $W$ (allowing loops, merging repeated arcs), with $G_b = H'[V_2]$. As in Astra #116 §3, $d^-_G \le 2$, $G_b$ is oriented, and $G$ has at most $r/2$ loop vertices. Astra #116's 2-color hole-rotation lemma gives disjoint $R, B \subseteq V_2$ with $G[R], G_b[B]$ acyclic, maximizing first $|R|$ then $|B|$, with $h = |V_2 \setminus (R \cup B)| \le r/4$. Then $K' = R \cup W \cup V_4$ is a maximum-cardinality acyclic set in $H'$. Adjoin all but one vertex of each removed pure $V_3$-cycle to form $K \subseteq T_{\ge 2}$, which is acyclic in $D^{\mathrm{asym}}$, and apply the Target Lemma on $D[F]$ to obtain a 2-QK $R_0$ of $D[F]$ with $K \subseteq B_F(R_0)$.

Apply Astra #116's Pruning Lemma (3) (or Theorem 1) with the global bound $\Delta^-(D) \le d$:
$$(d + 1)E + d\tau + \sigma \le d y.$$
Let $M = V(H') \setminus B_F(R_0) \subseteq V_2$ and $m = |V_2| - |M|$. Since $(K' \cap R_0) \cup (M \cap B)$ is acyclic in $H'$, maximality of $|K'|$ gives $|K' \cap I_F(R_0)| \ge |M \cap B| \ge |M| - h$. Counting vertex-disjoint contributions to $(d + 1)E + d\tau + \sigma$:
- **On $H'$:** at least
  $$(d + 1)(m + 2r + 3|V_4|) + d(|M| - h) = d(|V_2| + 2r + 3|V_4|) + m + (2r - dh) + 3|V_4| \ge d(|V_2| + 2r + 3|V_4|),$$
  since $4h \le r$ and $d \le 8$ imply $dh \le 8h \le 2r$.
- **On each removed pure $V_3$-cycle $C$ of length $\ell$:** if $C \subseteq B_F(R_0)$, it contributes $(d + 1)(2\ell) \ge d(2\ell)$. Otherwise exactly one vertex $v \in C$ is missed; its successor $v^+$ lies in $I_F(R_0)$ (contributing $+d$ to $d\tau$), and its next vertex $v^{++}$ (distinct from $v, v^+$ since $\ell \ge 3$) either lies in $R_0 \cap T$ (so $v^+ \in I_F(R_0 \cap T)$ contributes $+1$ to $\sigma$) or lies in $I_F(R_0)$ (distinct from $v^+$, contributing $+d \ge 1$ to $d\tau$). The total contribution is at least
  $$2(d + 1)(\ell - 1) + d + 1 = 2d\ell + (2\ell - d - 1) \ge 2d\ell,$$
  since $2\ell \ge d + 1$.

Summing over $H'$ and all removed cycles gives $(d + 1)E + d\tau + \sigma \ge dL$, so $y \ge L$ and $2|Q| \le n$. $\square$

*Sharpness of the method:* At $d = 9$, $2r - dh \ge 0$ breaks for $r = 4, h = 1$ ($8 - 9 = -1$). Notice Theorem 2 encompasses complete digraphs $DK_7$ ($d^- = 6, d^-_{\mathrm{asym}} = 0$) and $DK_8$ ($d^- = 7, d^-_{\mathrm{asym}} = 0$), and every digon-rich digraph with $\Delta^- \le 8$, $\Delta^-_{\mathrm{asym}} \le 5$, and no pure asymmetric $C_3$ or $C_4$.

*Lean 4.35 formalizability:* **9.5/10** (~40–80 lines in `IndegreeFive.lean`, reusing `min_qk_pruning_engine`, `two_color_hole_rotation_loops`, and `target_lemma_on_asym_acyclic` verbatim; only the two arithmetic bounds `d ≤ 8` and `d + 1 ≤ 2 * ℓ` change).

### Corollary 2.1 — Exact structural constraints when $d = 6$, $\Delta^-_{\mathrm{asym}}(D) \le 5$, and $C_3$s are allowed (PROVED)

Suppose $\Delta^-(D) \le 6$ and $\Delta^-_{\mathrm{asym}}(D) \le 5$ (no cycle hypothesis). Applying Theorem 1's unweakened inequality $6E + 5\tau + \sigma \le 5|Z| + 6\delta = 5y + \delta$ to the exact same construction as Theorem 2:
- On $H'$: $6(m + 2r + 3|V_4|) + 5(|M| - h) = 5(|V_2| + 2r + 3|V_4|) + m + (2r - 5h) + 3|V_4| \ge 5L_{H'}$ (since $5h \le 5r/4 \le 2r$).
- On every pure $V_3$-cycle of length $\ell \ge 3$ (including $\ell = 3$!): $12(\ell - 1) + 5 + 1 = 12\ell - 6 \ge 10\ell = 5(2\ell)$.

Hence $5L \le 5y + \delta$. Therefore, **if $y < L$ (a minimum-QK counterexample):**
1. **$\delta \ge 5(L - y) \ge 5$** (so $\delta \le 4$ closes completely even with asymmetric $C_3$s!).
2. If $H' = \emptyset$ and no removed pure $V_3$-cycle has length $\ge 4$, writing $t_{\mathrm{full}}$ and $t_{\mathrm{miss}}$ for the counts of fully covered and 1-missed pure $V_3$-triangles, $E + \tau + u + \delta \le L - 1$ gives $6t_{\mathrm{full}} + 5t_{\mathrm{miss}} + u + \delta \le 6t_{\mathrm{full}} + 6t_{\mathrm{miss}} - 1$, so $t_{\mathrm{miss}} \ge \delta + u + 1 \ge 7$ (since $E > 0 \implies u \ge 1$). Thus at least **7** pure $V_3$-triangles of $d^-_{\mathrm{asym}} = 5$ vertices must each miss a vertex under $R_0$.

*Lean 4.35 formalizability:* **9/10** (~25 lines on top of Theorem 1 and Theorem 2).

## 4. The Uniform Half-Credit Sub-Conjecture for $V_2$ ($\Delta^- \le 3$)

In $V_2$ alone ($w = 2$, $d^-_F \le 3$), Theorem 1's target $7E + 6\tau + \sigma \ge 6L$ is implied by the uniform half-credit inequality
$$\max_{R_0 \in \mathcal{QK}(G)} \bigl(|R_0| + 2|I_G(R_0)|\bigr) \ge |V(G)| \qquad \Longleftrightarrow \qquad \max_{R_0 \in \mathcal{QK}(G)} \bigl(|I_G(R_0)| - |V(G) \setminus B_G(R_0)|\bigr) \ge 0. \tag{H}$$
(Recall by Astra #116 §5.1 that (H) over *all* digraphs $G$ with arbitrary weights is equivalent to the full Erdős–Székely conjecture; here we only ask it for $\Delta^-(G) \le 3$, sinks and digons allowed.)

- **PROVED for $\Delta^-(G) \le 1$ (induction):** Delete $B_G(v)$ for any $v$, apply IH to $H = G \setminus B_G(v)$ to get $R'$. If $v \notin I_G(R')$, take $R' \cup \{v\}$ (gain $\ge 1 + 2d^-(v) - (1 + d^-(v)) = d^-(v) \ge 0$). If $v \in I_G(R')$, take $R'$ (gain $\ge 2 - (1 + d^-(v)) = 1 - d^-(v) \ge 0$).
- **PROVED for $\Delta^-(G) \le 2$ (even with digons and sinks!):** Maximize $|R|$ ($G^{\mathrm{asym}}[R]$ acyclic) then $|B|$ ($G^{\mathrm{asym}}[B]$ acyclic). By Astra #116's 2-color lemma (no loops), $h = 0$ so $V = R \sqcup B$. Apply the Target Lemma to $K = R$ to get $R_0 \in \mathcal{QK}(G)$ with $R \subseteq B_G(R_0)$. Then $(R \cap R_0) \cup (V \setminus B_G(R_0))$ is acyclic in $G^{\mathrm{asym}}$, so $|I_G(R_0)| \ge |R \cap I_G(R_0)| \ge |V \setminus B_G(R_0)|$. (*Lean 4.35 formalizability:* **9.5/10**, ~20 lines!)
- **GENUINELY OPEN for $\Delta^-(G) \le 3$:** Holds exhaustively on all 4,096 loopless digraphs on $n = 4$ (and all 64 on $n = 3$) and with exact equality on `C_3`, `QR_7`, `Circ_5(1,2)`, `Circ_7(1,2,3)`, and `C_3[I_3]` (all hitting $|R_0| + 2|I_G(R_0)| = n$, and $7E + 6\tau + \sigma = 7n$ on `C_3, QR_7, Circ_5(1,2), Circ_7(1,2,3)`), and strictly on `C_3 × DK_2` ($7/6$). Note that (H) on $V_2$ alone still does not automatically extend to $F = V_2 \cup Z$ without preventing $Z$ from interfering with $V_2$.

## 5. Verification Summary (`verify_b5.py`)

Command run from `C:\Users\briel\code\datg`:
```text
python -B C:\Users\briel\code\datg\tools\audit_zero_float.py C:\Users\briel\code\datg\studies\targets\es\helium_b5_delta6_q2_half\verify_b5.py
```
Result: **EXIT 0**, `[AST PASS]` (`7994` AST nodes, `0` floats, `0` `/`, stdlib-only imports), `[RUN PASS]` (`0` warnings, `0` `__pycache__`).

| Section | Exact scope verified |
|---|---|
| §1 Theorem 1 exhaustive | All `2,429` nonempty sink-free loopless digraphs on $n = 1..4$, `7,602` minimal-pruning traces (verifying `Dis` cap, `u'=0` collapse, actual `Q_new` validity and cardinality, `S(R')` swap, both unweakened inequalities). |
| §1 Theorem 1 witness & grid | Explicit $d = 6$, $n = 13$ digraph with $|S(R')| = 1$ shrinking $|Q| = 4$ to $|Q_{\mathrm{swap}}| = 3$; algebraic grid check of `139,976` feasible tuples for $d = 2..8$. |
| §1 Barriers A, B, C | Exact numerical gaps and feasible $(k, \delta, u, |Z|)$ tuples; legal $\Delta^- = 6$ digon-free realizations ($n = 169, 124, 402$) with explicit defeating 2-QKs (sizes $20, 13, 46$). |
| §2 Barrier D | Exact `max |R|, max |B|, h` for $QR_7$ (`3, 3, 1`), $G_8$ (`5, 2, 1`), and digon-free directed-$C_3$-free 3-in-regular $G_{16}$ (`12, 3, 1`), plus kernel `[0, 2, 8, 9, 10, 11]` on $G_{16}$ (`r + 2t = 26`). |
| §3 Theorem 2 & Cor 2.1 | Charge inequalities for $d = 5..8$ (and failure at $d = 9$); Cor 2.1 bound (`delta >= 5`, `c_3 >= 7`); $DK_7, DK_8$; `76` seeded sink-free Theorem-2 digraphs ($n = 6..8$, $d^- \le 6$, $d^-_{\mathrm{asym}} \le 5$, $C_3$-free in $D^{\mathrm{asym}}$). |
| §4 Half-credit (H) | All `64` digraphs on $n = 3$ and all `4,096` digraphs on $n = 4$ satisfy (H) (and all `64` + `2,401` with $\Delta^- \le 2$ satisfy `asym h = 0`); `6` named tight $\Delta^- \le 3$ families. |

## 6. Lean 4.35 Formalization Roadmap & Next Attack

| Target | Status | Lean 4.35 rating | Recommended next step |
|---|---|---:|---|
| Theorem 1 (sharpened pruning + `Dis` cap + `S(R')`) | **Proved** | 10/10 | Patch `pruning_from_decomp` in `IndegreeFive.lean` (~50 lines). |
| Theorem 2 ($\Delta^- \le d \le 8, \Delta^-_{\mathrm{asym}} \le 5$, pure asym-cycle-free) | **Proved** | 9.5/10 | Instantiate `deltaIn_le_five_es_qk_hr` logic with `d ≤ 8` and `2ℓ ≥ d+1` (~60 lines). |
| Corollary 2.1 ($d=6, \Delta^-_{\mathrm{asym}} \le 5 \implies \delta \ge 5, c_3 \ge 7$) | **Proved** | 9/10 | ~25 lines on top of Theorem 1 + Theorem 2. |
| (H) for $\Delta^- \le 1, 2$ (digons & sinks allowed) | **Proved** | 9.5/10 | ~20 lines from `two_color_hole_rotation_loops` + `target_lemma_on_asym_acyclic`. |
| Full $\Delta^- \le 6 \implies q_2(D) \le \lfloor n/2 \rfloor$ | **Open** | — | Needs an **$A$-layer replacement lemma** covering $T \setminus D_0$ via $A$ when $\mathrm{Dis}(R')$ blocks $X$ (to kill Barriers A, B, C), plus a direct proof of (H) (with $Z$-robustness) for $V_2$ at $d^-_F \le 3$ (to bypass Barrier D). |
