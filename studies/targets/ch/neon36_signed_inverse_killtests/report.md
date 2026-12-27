# Neon 36 (Wave D) · Signed-Inverse Kill-Tests, Cooperative Replacement-LP Cuts, and Exact-Load Antipodal Elimination for `CH(q)`

**Executive Verdict.** General `CH(q)` and `CH(3)` remain open. All three falsifiable kill-tests proposed by [Astra 118](../astra118_datg_close_ch/report.md) are **decisively resolved** with exact rational proofs and witnesses, accompanied by nine new exact theorems closing genuinely non-VT `CH(q)` classes and sharply locating every remaining barrier:

| Astra #118 Kill-Test / Strike | Verdict | Decisive Witness or Exact Theorem | Brutally Honest Scope / Remaining Open Gap | Lean 4.35 Formalizability |
|---|---|---|---|---|
| **Kill-Test 1 & Strike 1** · Signed inverse local sign pattern on saturated bilateral antichains (`QFree(q)`) | **REFUTED** (local positivity achieved on $\{i, i \to j, j \to i\}$) + **Exact Trace-Deficit Localization** | **Rung 3:** $n=29, q=3$ ($\langle 7\rangle \le \mathbb{F}_{29}^\times$): all $B_{ij}, B_{ji} > 0$, $B_{ii} < 0$. **Rung 4 (Kill-Test 1 Refutation):** $n=63, q=5$ ($\langle 52\rangle \le \mathbb{Z}_{63}^\times$); $n=79, q=3$ ($\langle 8\rangle \le \mathbb{F}_{79}^\times$, 8-digit denom $18{,}406{,}713$); $n=139, q=3$ ($\langle 6\rangle \le \mathbb{F}_{139}^\times$). All $B_{ii}, B_{ij}, B_{ji} > 0$; negative entries sit **strictly on non-adjacent pairs**. **Theorem 1A** gives exact Sherman-Morrison & trace-deficit non-edge bound $< -n/q$ and a 3-line skew-symmetry proof of `CH(2)`. **Theorem 1B** gives direct weighted SNC(3) gap $u_j + 3u(I_j) \le T - 2$. | No local sign pattern on $\{i, i \to j, j \to i\}$ can rule out $B \ge 0$ in `QFree(q)`. For $q = 3$, negative entries can hide exclusively on bidirectional distance-2 non-edges (inside the negative support of $P = 2N + N^{\mathsf T}$), and even $(A^2_{0,t}, A^2_{t,0}) = (4,4)$ splits by sign. Proving a negative entry exists on non-edges in general is equivalent to full `CH(q)`. | **High / Easy–Moderate.** Theorems 1A–1B are pure finite matrix algebra + `GaloisResidual` SNC(3). Cyclotomic witnesses certify via $N B_{\mathrm{num}} = D I$ (decidable integer identity). |
| **Kill-Test 2 & Strike 2** · Replacement-LP baseline on $I(qd+1,d)$ & non-VT exact `CH(q)` classes | **EXACT CLOSED FORMS** + **New Non-VT Exact `CH(q)` Classes Closed** | **Theorem 2A:** Exact closed-form $\mathrm{cost}(K; \mathbf{1})$ for ALL proper forward-ball deletions and retentions on $I(qd+1, d)$ ($q \ge 3, d \ge 1$): always $> |F|$ except $(k=q-1, d=1)$ (deletion) and $k=0$ (retention). Shortest $(q+1)$-cycle $C = \{0, d, \dots, qd\}$ achieves **exact cooperative equality** $\mathrm{cost}(C; \mathbf{1}) = q(d-1) = |F|$ despite $d-1$ exterior double receivers. **Theorem 2B:** Exact iff characterization of weight-universal reducible shores. **Theorem 2C:** Common-successor closure, cut-vertex dichotomy (closing exact weighted `CH(q)` for **all 1-sums / block-cacti** of known blocks — arbitrarily irregular non-VT graphs!), matching-separator closure, and sharp degree-1 rigidity. **Theorem 2D:** Cooperative tight-subgraph load bound & bilateral cut-flow identity $\Phi(K\to F) - \Phi(F\to K) = v(K) - u(K)$. | Pure forward-ball deletion on $I(qd+1, d)$ never yields strict reduction; equality shores on exact extremizers must themselves be exact extremizers ($|K| \equiv 1 \pmod q$). Finding a reducible shore on 2-strongly-connected dense irregular `QFree(q)` digraphs without common-successor cuts remains open. | **High / Easy–Moderate.** Theorems 2A–2D use finite LP weak/strong duality (`TotalUnimodularity` / Farkas interface) and elementary finite set sums. |
| **Kill-Test 3 & Strike 3** · Exact dual load $4$ at $q = 3$ for Theorem A3 interval cleanup without hypothesis (4) | **PROVED FOR ALL PURELY ANTIPODAL UNCOVERED SETS** (with sharp threshold at $\varepsilon = 0$) | **Theorem 3A:** Universal mod-$q$ order/strict-support obstruction: $\det(I+qA) \equiv 1 \pmod q \implies w_v \equiv 1 \pmod q$ in $\mathbb{Z}_{(q)}$ (never zero!) and $N w = 0 \implies n \equiv 1 \pmod q$, eliminating Astra #118's $G_9$ and ALL 9-vertex graphs unconditionally (unique solve on $G_9$ has $w = \frac{1}{77}(68,62,164,-82,68,62,164,-82,-64)$, sum $360/77 \ne 4$; sharp approximate-load supremum on $G_9$ is $4 - e < 4$). **Theorem 3B:** 6-line Gordan + mod-$q$ Exact-Load Structural Rigidity (any $w > 0, Nw \ge 0$ with one strict row gives a strict `CH(q)` failure; exact extremizers must be saturated, strongly connected bilateral antichains). **Theorem 3C:** At ANY load $\ge 4 + \varepsilon$ ($\varepsilon \ge 0$), NO `QFree(3)` graph with 4 cores satisfying A3(2)–(3) and nonempty purely antipodal uncovered set $U = U_{02} \sqcup U_{13}$ can exist (unconditional on order-minimal failures $\varepsilon = 4/T > 0$; conditional on weighted `CH(3)` on proper induced subgraphs at $\varepsilon = 0$). | **Brutally honest scope:** Theorem 3C completely eliminates purely antipodal uncovered sets (and regular uncovered sets with no illegal light-to-light cross-arcs) WITHOUT hypothesis (4), explaining why $G_9$ required load $4 - 2e < 4$. Hypothesis (4) is **not** eliminated for mixed uncovered sets carrying illegal light-to-light arcs or for Place 2 of Astra #118 A3 (illegal light-to-light arcs at $q = 3$, general $d \ge 1$). | **High / Moderate.** Theorems 3A–3B are 6–10 lines of linear algebra + Gordan + $\mathbb{Z}/q\mathbb{Z}$ congruence. Theorem 3C is a 5-step finite weight-summation argument on induced subgraphs $G[K_i]$ and $G[K_i \cup S_i]$. |

All proofs below are self-contained mathematical arguments. Every finite counterexample, closed-form LP value, matrix identity, exhaustive shore check, and numerical inequality is independently certified in pure standard-library zero-float arithmetic by [verify_neon36.py](verify_neon36.py). No `.lean` files or other study directories were modified.

**Conventions.** Following Astra #118: finite nonempty simple loopless digraphs $G = (V, E)$, $n = |V|$, $A_{ij} = 1$ iff $i \to j$, $O_i = \{j : i \to j\}$, $I_i = \{j : j \to i\}$, $\overline{N}(i) = V \setminus (\{i\} \cup O_i \cup I_i)$ (non-adjacent pairs), $QFree(q)$ means directed girth $> q$, $I(qd+1, d)$ is the cyclic interval circulant with jumps $\{1, \dots, d\} \pmod{qd+1}$, $M = I + qA$, $N = M - J$, and when $N$ is invertible $B = N^{-1}$, $u = B\mathbf{1}$, $v = B^{\mathsf T}\mathbf{1}$, $T = \mathbf{1}^{\mathsf T} B \mathbf{1}$. A graph is a **saturated bilateral antichain (SBA)** in $QFree(q)$ if it is arc-maximal $QFree(q)$ and both $\{O_i\}$ and $\{I_i\}$ are inclusion antichains. Write $\mathbb{Z}_{(q)} = \{a/b \in \mathbb{Q} : \gcd(b, q) = 1\}$.

---

## I. Kill-Test 1 & Strike 1: Full Local-Sign Refutation and Exact Trace-Deficit Localization

### I.1. Refutation of the Full Local Sign Conjecture (Complete 4-Rung Ladder)

Astra #118 proved that `CH(q)` is 100% equivalent to the absence of an invertible SBA `QFree(q)` digraph with $B = N^{-1} \ge 0$, refuted negativity on reverse arcs alone ($9$v, $q = 5$) and on diagonal $\cup$ reverse arcs ($12$v circulant $\{1, 3, 7\}$, $q = 3$), and posed **Kill-Test 1**: whether an invertible SBA `QFree(q)` digraph can satisfy
$$B_{ii} \ge 0, \qquad B_{ij} \ge 0, \qquad B_{ji} \ge 0 \qquad \text{for every vertex } i \text{ and every arc } i \to j,$$
forcing **every** negative entry of $B$ onto non-adjacent (missing) pairs $\{i, j\}$.

**Why small and irregular screens miss the counterexample.** Across all $409$ invertible circulant SBAs from Astra #118 ($n \le 25, 3 \le q \le 6, d \le 6$), plus $270$ irregular periodic/Cayley-saturated SBAs, $2{,}100$ random saturated `QFree(q)` digraphs, and $7{,}196$ random strongly connected `QFree(q)` digraphs, **zero** instances had $B_{ij} \ge 0$ on all forward arcs $i \to j$. However, the forward-arc sum $\operatorname{tr}(A^{\mathsf T} B) = \sum_{i \to j} B_{ij}$ *can* turn positive once $n$ grows (e.g., on the $24$v $q = 5$ circulant with jumps $\{1, 4, 13\}$, $\sum_{j \in J} B_{0, j} = +\frac{459{,}362{,}377}{102{,}059{,}275{,}328} > 0$, even though $B_{0, 1} = B_{0, 13} = -\frac{176{,}215{,}041}{102{,}059{,}275{,}328} < 0$).

**The cyclotomic mechanism.** On a circulant on $\mathbb{Z}_n$ whose jump set $H \le \mathbb{Z}_n^\times$ is a multiplicative subgroup with $-1 \notin H$, multiplication by $H$ acts **transitively** on all forward arcs $H$ and on all reverse arcs $-H$. Consequently all forward-arc entries $B_{0, j}$ ($j \in H$) are **identically equal** to $\frac{1}{|H|}\sum_{s \in H} B_{0, s}$, and all reverse-arc entries $B_{0, -j}$ are identically equal. Whenever $\sum_{s \in H} B_{0, s} > 0$ and $B_{0, 0} > 0$, local positivity holds across the **entire** graph. This completes the full 4-rung refutation ladder on invertible SBA `QFree(q)` digraphs:

| Rung | Local subset forced $\ge 0$ | Exact SBA `QFree(q)` witness | Reduced denom $D$ | Exact $(B_{ii}, B_{ij}, B_{ji}) \times D$ | Negative support |
|---|---|---|---|---|---|
| 1 (Astra #118) | Reverse arcs $j \to i$ | $n=9, q=5$, 3-periodic `h9` | $9{,}052$ | diag $-462$, fwd $<0$, rev $\in \{691, 886\}$ | diag, fwd, non-edges |
| 2 (Astra #118) | Diag $\cup$ reverse arcs | $n=12, q=3$, circulant $\{1, 3, 7\}$ | $12{,}544{,}000$ | diag $+123{,}200$, fwd $<0$, rev $>0$ | fwd, non-edges |
| **3 (Neon #36)** | **Forward $\cup$ reverse arcs** | **$n=29, q=3$, $H = \langle 7\rangle \le \mathbb{F}_{29}^\times$ ($d=7$)** | **$9{,}499$** | **diag $-846$, fwd $+29$, rev $+428$** | **diag, non-edges only** |
| **4a (Neon #36)** | **Full local $\{i, i\to j, j\to i\}$** | **$n=63, q=5$, $H = \langle 52\rangle \le \mathbb{Z}_{63}^\times$ ($d=6$)** | **$4{,}626{,}892{,}224{,}032$** | **diag $+424{,}259{,}768{,}161$, fwd $+10{,}272{,}548{,}969$, rev $+135{,}268{,}069{,}129$** | **26/50 non-edges per row ONLY** |
| **4b (Neon #36)** | **Full local $\{i, i\to j, j\to i\}$** | **$n=79, q=3$, $H = \langle 8\rangle \le \mathbb{F}_{79}^\times$ ($d=13$)** | **$18{,}406{,}713$** | **diag $+429{,}128$, fwd $+137{,}057$, rev $+448{,}862$** | **39/52 non-edges per row ONLY** |
| **4c (Neon #36)** | **Full local $\{i, i\to j, j\to i\}$** | **$n=139, q=3$, $H = \langle 6\rangle \le \mathbb{F}_{139}^\times$ ($d=23$)** | **$108{,}804{,}651$** | **diag $+3{,}496{,}622$, fwd $+515{,}132$, rev $+1{,}503{,}350$** | **69/92 non-edges per row ONLY** |

*(Non-saturated control: $n=20, q=3, H = \langle 3\rangle = \{1, 3, 7, 9\} \le \mathbb{Z}_{20}^\times$ already achieves $B_{0,0} = \frac{1332}{28336} > 0$, $B_{0,\mathrm{fwd}} = \frac{65}{28336} > 0$, $B_{0,\mathrm{rev}} = \frac{1913}{28336} > 0$, showing local positivity is even easier without saturation.)*

#### Exact 7-Orbit Anatomy of the Prime-Order $q = 3, n = 79$ Counterexample

Take $G_{79} = \mathrm{Cay}(\mathbb{F}_{79}, H)$ where $H = \langle 8\rangle = \{1, 8, 10, 18, 21, 22, 38, 46, 52, 62, 64, 65, 67\}$ is the index-$6$ subgroup of sextic residues in $\mathbb{F}_{79}^\times$ ($|H| = 13$, $-1 \notin H$). Direct distance verification confirms $d(j, 0) = 3$ for all $j \in H$ (`QFree(3)`), $d(t, 0) = 2$ for all $t \in \mathbb{F}_{79} \setminus (\{0\} \cup H \cup (-H))$ (saturated), and distinct out-neighborhoods (bilateral antichain). Because $\mathbb{F}_{79}$ decomposes into $7$ orbits under $H$, the $79 \times 79$ inverse $B = N^{-1}$ takes **only 7 exact rational values**, with common denominator $D = 18{,}406{,}713$ (certified by full $79 \times 79$ integer product $N B_{\mathrm{num}} = D I$ in `verify_neon36.py`):

| Orbit | Role | Rep $t$ | Size | Exact $D \cdot B_{0, t}$ | Sign | $(d(0,t), d(t,0))$ | $(A^2_{0,t}, A^2_{t,0})$ | $(A^3_{0,t}, A^3_{t,0})$ |
|---|---|---:|---:|---:|---|---|---|---|
| $0$ | Diagonal | $0$ | $1$ | $+429{,}128$ | $+$ | $(0, 0)$ | $(0, 0)$ | $(0, 0)$ |
| $1$ | Forward arcs ($H$) | $1$ | $13$ | $+137{,}057$ | $+$ | $(1, 3)$ | $(2, 0)$ | $(21, 36)$ |
| $6$ | Reverse arcs ($-H$) | $12$ | $13$ | $+448{,}862$ | $+$ | $(3, 1)$ | $(0, 2)$ | $(36, 21)$ |
| $4$ | Non-edge coset | $4$ | $13$ | $+32{,}225$ | $+$ | $(2, 2)$ | $(4, 4)$ | $(30, 33)$ |
| $5$ | Non-edge coset ($-4$) | $6$ | $13$ | $-113{,}089$ | $-$ | $(2, 2)$ | $(4, 4)$ | $(33, 30)$ |
| $3$ | Non-edge coset | $3$ | $13$ | $-267{,}529$ | $-$ | $(2, 2)$ | $(2, 1)$ | $(22, 27)$ |
| $2$ | Non-edge coset ($-3$) | $2$ | $13$ | $-306{,}841$ | $-$ | $(2, 2)$ | $(1, 2)$ | $(27, 22)$ |

**Two structural takeaways from this table:**
1. **At $q = 3$, even the 2-path multiplicity $(A^2_{0, t}, A^2_{t, 0})$ does not determine the sign of $B_{0, t}$:** orbits $4$ and $5$ both have $(A^2_{0, t}, A^2_{t, 0}) = (4, 4)$, yet orbit $4$ is strictly positive ($+32{,}225/D$) and its negative orbit $5$ is strictly negative ($-113{,}089/D$), splitting only at $A^3$ ($(30, 33)$ vs $(33, 30)$).
2. **At $q = 5$ ($n = 63, H = \langle 52\rangle$), negative non-edges span all three non-edge distance classes:** $(2, 4)$ has $3$ negative / $12$ positive entries per row, $(3, 3)$ has $14$ negative / $6$ positive, and $(4, 2)$ has $9$ negative / $6$ positive.

### I.2. Proof Strike 1: Where Negativity MUST Occur (Exact Trace-Deficit & SNC(3) Theorems)

**Theorem 1A (Sherman-Morrison, Exact Trace-Deficit Sign Obstruction, and 3-Line Proof of `CH(2)` — all $q \ge 2$).**
Let $G$ be any finite digraph on $n$ vertices, $q \ge 2$, $M = I + qA$, and $N = M - J$.
1. *(Universal invertibility of $M$ & Sherman-Morrison)* Since $M \equiv I \pmod q$, $\det(M) \equiv 1 \pmod q$, so $M$ is invertible over $\mathbb{Q}$ with $M^{-1} \in \mathbb{Z}_{(q)}^{n \times n}$. Put $u_0 = M^{-1}\mathbf{1}$, $v_0 = (M^{\mathsf T})^{-1}\mathbf{1}$, and $S = \mathbf{1}^{\mathsf T} M^{-1}\mathbf{1}$. Then $N$ is invertible iff $S \ne 1$, in which case
   $$B = N^{-1} = M^{-1} + \frac{u_0 v_0^{\mathsf T}}{1 - S}, \qquad u = \frac{u_0}{1 - S}, \qquad v = \frac{v_0}{1 - S}, \qquad T = \frac{S}{1 - S}.$$
2. *(Exact Trace-Deficit Identity)* Whenever $N$ is invertible,
   $$q \sum_{i \to j} B_{ji} = n + T - \operatorname{tr} B, \qquad q \sum_{i \to j} B_{ij} + q \sum_{\substack{i \ne j \\ i \nrightarrow j,\; j \nrightarrow i}} B_{ij} = (q - 1)(T - \operatorname{tr} B) - n. \tag{1}$$
3. *(Exact Non-Edge Localization)*
   - Whenever $(q - 1)(T - \operatorname{tr} B) < n$ (in particular on **every** $d$-regular `QFree(q)` digraph with $1 + qd < n$ and $\operatorname{tr} B \ge 0$, where $T = \frac{n}{1 + qd - n} < 0$), if $B_{ii}, B_{ij}, B_{ji} \ge 0$ locally, then the non-edge sum satisfies
     $$\sum_{\substack{i \ne j \\ i \nrightarrow j,\; j \nrightarrow i}} B_{ij} \le \frac{(q - 1)(T - \operatorname{tr} B) - n}{q} < -\frac{n}{q}.$$
   - More generally, for **every** invertible `QFree(q)` digraph satisfying weighted `CH(q)`, $Nu = \mathbf{1} > 0$ and $N^{\mathsf T}v = \mathbf{1} > 0$ forbid $u \ge 0$ and $v \ge 0$, so there exist $i, k \in V$ with $u_i < 0$ and $v_k < 0$. Under local nonnegativity, **every** row $i$ with $u_i < 0$ satisfies $\sum_{j \in \overline{N}(i)} B_{ij} \le u_i < 0$ (and symmetrically every column $k$ with $v_k < 0$ has $\sum_{j \in \overline{N}(k)} B_{jk} \le v_k < 0$). At saturated $q = 3$, every non-adjacent pair has $d(i,j) = d(j,i) = 2$, placing these negative entries strictly inside the negative support of Astra #118's SNC(3) matrix $P = 2N + N^{\mathsf T}$.
4. *(3-Line Linear-Algebra Proof of `CH(2)`)* At $q = 2$, a saturated `QFree(2)` digraph is a tournament ($A + A^{\mathsf T} = J - I$, zero non-edges). Hence $N + N^{\mathsf T} = 2I + 2(J - I) - 2J = 0$, so $N$ and $B = N^{-1}$ are skew-symmetric: $\operatorname{tr} B = 0$, $T = 0$, and (1) collapses to $2\sum_{i \to j} B_{ij} = -n < 0$. Thus no invertible saturated `QFree(2)` digraph has $B \ge 0$, proving `CH(2)` via Theorem A2. *(Moreover, $\det(N) = 0$ for every odd-$n$ tournament and $\det(N) = \mathrm{Pf}(N)^2 \equiv 1 \pmod 2$ is an odd square for every even-$n$ tournament.)*

**Proof.** (1) $\det(M) \equiv \det(I) = 1 \pmod q$ follows by reducing the integer Leibniz expansion modulo $q$; Sherman-Morrison applies directly to $N = M - \mathbf{1}\mathbf{1}^{\mathsf T}$. (2) The first identity is $\operatorname{tr}(NB) = n$ since $N = I + qA - J$. Writing $T = \operatorname{tr} B + \sum_{i \to j} B_{ji} + \sum_{i \to j} B_{ij} + \sum_{\text{non-edges}} B_{ij}$, multiplying by $q$, and subtracting $q\sum_{i \to j} B_{ji} = n + T - \operatorname{tr} B$ yields (1). (3)–(4) follow immediately by dropping nonnegative terms. $\square$

*Remark on asymmetry between forward and reverse arcs.* Identity (1) explains the empirical phenomenon observed throughout Astra #118 and Neon #36: $q\sum B_{ji}$ carries a $+n$ term (pushing reverse arcs positive), whereas $q\sum B_{ij} + q\sum_{\text{non-edges}} B_{ij}$ carries a $-n$ term (pushing forward arcs + non-edges negative). Only when non-edges absorb the entire $-n$ deficit *and* automorphism transitivity prevents individual forward arcs from dipping negative (as in $G_{63}, G_{79}, G_{139}$) can all local entries be positive.

**Theorem 1B (Direct Weighted SNC(3) Reverse-Load Gap on Order-Minimal `CH(3)` Failures).**
Let $(G, u, v)$ be an order-minimal weighted `CH(3)` failure normalized as in Astra #118 Theorem A2 ($u = B\mathbf{1} > 0$, $v = B^{\mathsf T}\mathbf{1} > 0$, $Mu = M^{\mathsf T}v = (T+1)\mathbf{1}$, $u(V) = v(V) = T$). Then:
1. There exists $j \in V$ such that $u_j + 3 u(I_j) \le T - 2$, equivalently $u(O_j) - u(I_j) \ge 1$.
2. Symmetrically, there exists $k \in V$ such that $v_k + 3 v(O_k) \le T - 2$, equivalently $v(I_k) - v(O_k) \ge 1$.
3. $T > 2$ strictly (indeed $T \ge 2 + u_j + 3u(I_j) > 2$).

**Proof.** For any digraph and any weight $u$, $2(u_j + 3u(O_j) - T) + (u_j + 3u(I_j) - T) = 3(u(O_j) - u(\overline{N}(j)))$ identically (since $T = u_j + u(O_j) + u(I_j) + u(\overline{N}(j))$). Since $G$ is `QFree(3)`, the real-weighted second-neighborhood theorem yields $j \in V$ with $u(O_j) \le u(N^{++}_j) \le u(\overline{N}(j))$. Substituting $u_j + 3u(O_j) - T = 1$ gives $2 + (u_j + 3u(I_j) - T) \le 0$, hence $u_j + 3u(I_j) \le T - 2$. Subtracting from $u_j + 3u(O_j) = T + 1$ gives $3(u(O_j) - u(I_j)) \ge 3$. Since $u > 0$, $T \ge 2 + u_j + 3u(I_j) > 2$. Reversing $G$ gives (2). $\square$

---

## II. Kill-Test 2 & Strike 2: Exact Replacement-LP Closed Forms and New Non-VT Exact `CH(q)` Classes

Recall Astra #118's shore-replacement LP for any partition $V = K \sqcup F$ ($K, F \ne \varnothing$) and weight $w \ge 0$:
$$\mathrm{cost}(K; w) := \min\{\mathbf{1}^{\mathsf T} z : z \ge 0,\; M_{KK} z \ge M_{KF} w_F\} = \max\{\lambda^{\mathsf T} M_{KF} w_F : \lambda \ge 0,\; M_{KK}^{\mathsf T}\lambda \le \mathbf{1}\}.$$
Since $M_{KF} = q A_{KF}$, swapping the summation order in the dual objective gives the key dual identity:
$$\mathrm{cost}(K; w) = \max\left\{ \sum_{f \in F} w_f \cdot q\,\lambda(I_f \cap K) \;:\; \lambda \ge 0,\; \lambda_u + q\,\lambda(I_u \cap K) \le 1\;\;(\forall u \in K) \right\}. \tag{2}$$
In any order-minimal weighted failure $(G, w)$ of $M w > w(V)\mathbf{1}$, every proper nonempty shore $K$ must satisfy $\mathrm{cost}(K; w) > w(F)$.

### II.1. Kill-Test 2 Baseline: Exact Closed-Form Costs on $I(qd+1, d)$ and Near-Critical Irregular Graphs

**Theorem 2A (Exact Forward-Ball and Shortest-Cycle Replacement Costs on $I(qd+1, d)$ — all $q \ge 3, d \ge 1$).**
On $G = I(qd+1, d)$ with uniform weight $w = \mathbf{1}$ and closed forward $k$-ball $B_k(0) = \{0, 1, \dots, kd\}$ ($0 \le k \le q - 1$):
1. *(Forward-ball deletion $F = B_k(0)$, $K = V \setminus B_k(0)$, $|F| = kd + 1$)*
   $$\mathrm{cost}(V \setminus B_k(0); \mathbf{1}) = \begin{cases} q & \text{if } k = 0,\; d = 1, \\ 2 - \frac{1}{q} & \text{if } k = 0,\; d \ge 2, \\ qd & \text{if } 1 \le k \le q - 1. \end{cases}$$
   In every case $\mathrm{cost} \ge |F|$, with strict inequality **everywhere** except $(k = q - 1, d = 1)$ where $\mathrm{cost} = q = |F|$.
2. *(Forward-ball retention $K = B_k(0)$, $F = V \setminus B_k(0)$, $|F| = (q - k)d$)*
   $$\mathrm{cost}(B_k(0); \mathbf{1}) = qd \ge (q - k)d = |F|,$$
   with equality **only** at $k = 0$ ($K = \{0\}$).
3. *(Cooperative shortest $(q+1)$-cycle shore $K = C = \{0, d, 2d, \dots, qd\}$, $|F| = q(d - 1)$)*
   $$\mathrm{cost}(C; \mathbf{1}) = q(d - 1) = |F| \qquad \text{for all } q \ge 3,\; d \ge 1,$$
   even though for every $d \ge 2$, the $d - 1$ exterior vertices $\{1, \dots, d - 1\} \subseteq F$ are **double receivers** of $C$ (each receiving arcs from both $0$ and $qd$), so vertex-by-vertex routing fails on $C$.
4. *(Equality-Shore Rigidity on Exact Extremizers)* If $(G, w)$ is any exact weighted `CH(q)` extremizer ($M w = w(V)\mathbf{1}, w > 0$, assuming weighted `CH(q)` on proper induced subgraphs), then every proper shore $K$ has $\mathrm{cost}(K; w) \ge w(F)$, with equality **only if $G[K]$ itself is an exact `CH(q)` extremizer** (hence $|K| \equiv 1 \pmod q$, strongly connected, saturated, bilateral antichain by Theorem 3B below).

**Proof.**
(1) For $1 \le k \le q - 1$: $K = \{kd + 1, \dots, qd\}$ is acyclic, vertex $qd$ is a sink in $G[K]$ with $d$ out-neighbors $\{0, \dots, d - 1\} \subseteq F$, and every vertex $i \in K$ with $O_i \cap F \ne \varnothing$ lies in $\{(q-1)d+1, \dots, qd\}$ and points to $qd$ (or equals $qd$). Setting primal $z_{qd} = qd$ (all other $z_u = 0$) satisfies $(M_{KK} z)_{qd} = qd$ and $(M_{KK} z)_i \ge q^2 d \ge qd$ for $(q-1)d+1 \le i < qd$. Dual $\lambda_{qd} = 1$ (all other $\lambda_u = 0$) is feasible since $qd$ has no out-neighbors in $K$, giving $\lambda^{\mathsf T} M_{KF}\mathbf{1}_F = qd$.
For $k = 0, d = 1$ ($C_{q+1}$): $qd = q$ is still a sink in $K = \{1, \dots, q\}$, giving $q$.
For $k = 0, d \ge 2$: $K = \{1, \dots, qd\}$, and $O_i \cap \{0\} \ne \varnothing$ iff $i \in \{qd - d + 1, \dots, qd\}$ (each contributing $q$). Primal $z_{qd} = 1$, $z_1 = 1 - 1/q$ (others $0$) gives $(M_{KK}z)_{qd} = 1 + q(1 - 1/q) = q$, $(M_{KK}z)_{qd - d + 1} = q$, and $(M_{KK}z)_i \ge q$ on all intermediate vertices, costing $2 - 1/q$. Dual $\lambda_{qd} = 1/q$, $\lambda_{qd - d + 1} = 1/q - 1/q^2$ (others $0$) is feasible because $qd$ is the only vertex in $K$ receiving from $qd - d + 1$ with nonzero $\lambda$ (checking $\lambda_{qd} + q\lambda_{qd-d+1} = 1/q + 1 - 1/q = 1$, and $qd - d + 1 \notin O_{qd} = \{1, \dots, d-1\}$ since $q \ge 3 \implies qd - d + 1 \ge 2d + 1 > d - 1$), giving objective $q(1/q + 1/q - 1/q^2) = 2 - 1/q$.
(2) In $K = B_k(0)$, vertex $kd$ is a sink in $G[K]$ with all $d$ out-neighbors $\{kd+1, \dots, (k+1)d\} \subseteq F$, and every vertex in $K$ seeing $F$ points to $kd$; primal $z_{kd} = qd$ and dual $\lambda_{kd} = 1$ match at $qd$.
(3) Every $u \in C = \{0, d, \dots, qd\}$ has exactly $d - 1$ out-neighbors in $F$, so $(M_{CF}\mathbf{1}_F)_u = q(d - 1)$. Primal $z_u = \frac{q(d-1)}{q+1}$ on $C$ gives $z_u + q z_{\mathrm{next}(u)} = q(d-1)$ with cost $q(d-1) = |F|$; dual $\lambda_u = \frac{1}{q+1}$ on $C$ gives matching objective $q(d-1)$.
(4) If $z \ge 0$ on $K$ achieves $\mathbf{1}^{\mathsf T} z \le w(F)$ with $M_{KK} z \ge M_{KF} w_F$, then $w' = w_K + z > 0$ satisfies $M_{KK} w' \ge w(V)\mathbf{1}_K \ge w'(K)\mathbf{1}_K$, so $N_{KK} w' \ge 0$. By Theorem 3B below, any strict inequality (either $\mathbf{1}^{\mathsf T} z < w(F)$ or any row slack $(M_{KK} z)_i > (M_{KF} w_F)_i$) produces a strict weighted `CH(q)` violation on $G[K]$. Thus $\mathbf{1}^{\mathsf T} z = w(F)$ and $N_{KK} w' = 0$. $\square$

**Exhaustive shore verification on $I(7, 2)$ and near-critical irregular saturated `QFree(q)` graphs:**
- **$I(7, 2)$ (all $126$ proper shores):** Exactly $14$ equality shores — the $7$ singletons ($|K| = 1$) and the $7$ induced $C_4$'s ($|K| = 4$), all satisfying $|K| \equiv 1 \pmod 3$. Minimum strict gap $\mathrm{cost}(K; \mathbf{1}) - |F| = 4/9$.
- **Astra #118's irregular $9$v $q = 5$ SBA (`h9`, out-degrees $1$ and $2$, all $510$ proper shores):** $48$ reducible shores at $w = \mathbf{1}$ (including singletons $\{1\}, \{2\}, \{4\}, \{5\}, \{7\}, \{8\}$ with cost $5 < 8$), yet **zero** common-successor shores.
- **Irregular saturated exact extremizer $C_4[I(7, 2), 1, 1, 1]$ ($n = 10, q = 3$, out-degrees $1, 1, 3, \dots, 3, 7$):** Under uniform weight $w = \mathbf{1}$, deleting $B_1(9)$ ($|F| = 8$) gives cost $3 < 8$ (gap $-5$); under the exact extremizer weight $w^* = (1, 1, 1, 1, 1, 1, 1, 7, 7, 7)$, every proper forward-ball deletion has $\mathrm{cost}(K; w^*) \ge w^*(F)$ (gap $+7$ on $B_1(9)$), achieving equality gap $0$ only when the retained shore is $I(7, 2)$ or a singleton!

### II.2. Proof Strike 2: Weight-Universal Shores, Non-VT Exact `CH(q)` Classes, and Cooperative Dual Bounds

**Theorem 2B (Exact Characterization of Weight-Universal Reducible Shores — all $q \ge 2$).**
Let $G$ be any digraph and $V = K \sqcup F$ ($K, F \ne \varnothing$). Then
$$\Big(\forall w \ge 0,\quad \mathrm{cost}(K; w) \le w(F)\Big) \quad \Longleftrightarrow \quad \forall f \in F,\quad \Big(I_f \cap K = \varnothing \;\;\text{or}\;\; \bigcap_{i \in I_f \cap K} (O_i \cap K) \ne \varnothing\Big).$$
Call such a shore $K$ a **common-successor shore**.

**Proof.** ($\Leftarrow$) For each $f \in F$, choose $u(f) \in \bigcap_{i \in I_f \cap K} (O_i \cap K)$ (or arbitrary $u(f) \in K$ if $I_f \cap K = \varnothing$) and set $z_u = \sum_{f : u(f) = u} w_f$. Then $z \ge 0$, $\mathbf{1}^{\mathsf T} z = w(F)$, and for each $i \in K$, $(M_{KK} z)_i \ge q \sum_{u \in O_i \cap K} z_u \ge q \sum_{f \in O_i \cap F} w_f = (M_{KF} w_F)_i$.
($\Rightarrow$) Fix $f \in F$ with $I_f \cap K \ne \varnothing$, and take $w = e_f$. Then $\mathrm{cost}(K; e_f) \le 1$, so there exists $z \ge 0$ on $K$ with $\sum_{u \in K} z_u \le 1$ and $z_i + q \sum_{u \in O_i \cap K} z_u \ge q$ for every $i \in I_f \cap K$. Since $i \notin O_i$, $z_i + \sum_{u \in O_i \cap K} z_u \le 1$, hence $q \le 1 + (q - 1)\sum_{u \in O_i \cap K} z_u$, forcing $\sum_{u \in O_i \cap K} z_u \ge 1$ and therefore $\operatorname{supp}(z) \subseteq O_i \cap K$ for every $i \in I_f \cap K$. Since $z \ne 0$, $\bigcap_{i \in I_f \cap K} (O_i \cap K) \supseteq \operatorname{supp}(z) \ne \varnothing$. $\square$

**Theorem 2C (Structural Closure Theorems & New Non-VT Exact `CH(q)` Classes — all $q \ge 2$).**
Let $(G, w)$ be an order-minimal weighted `CH(q)` failure. Then:
1. *(General Common-Successor Closure — extending Astra #118's cycle cut to arbitrary $\delta^+ \ge 1$ subgraphs)* For every nonempty $H_0 \subseteq V$ with $\delta^+(H_0) \ge 1$, define its **split receivers**
   $$S(H_0) := \left\{f \in V \setminus H_0 : I_f \cap H_0 \ne \varnothing \;\text{ and }\; \bigcap_{i \in I_f \cap H_0} (O_i \cap H_0) = \varnothing\right\}.$$
   Then the forward closure of $S(H_0)$ in $G - H_0$ fills $V \setminus H_0$: $H_0 \cup \operatorname{fwd}_{G - H_0}(S(H_0)) = V$. Symmetrically in $G^{\mathrm{rev}}$ for every $H_0$ with $\delta^-(H_0) \ge 1$.
2. *(Cut-Vertex Dichotomy & Exact `CH(q)` for All 1-Sums / Block-Cacti)* If $v \in V$ is a strong cut-vertex ($V \setminus \{v\} = A \sqcup B$, $A, B \ne \varnothing$, no arcs $A \to B$), then **necessarily $O_v \subseteq B$ and $I_v \subseteq A$**. In particular, **no 1-sum $G_1 \cup_v G_2$** (two nontrivial digraphs glued at a shared vertex $v$ with no cross-arcs between $G_1 - v$ and $G_2 - v$) can be order-minimal. Consequently, **exact weighted `CH(q)` holds for every `QFree(q)` block-cactus (arbitrary tree-gluing of 1-sums) whose 2-strongly-connected blocks satisfy weighted `CH(q)`** (e.g., arbitrary 1-sum trees of VT, Cayley, regular, or small `QFree(q)` blocks — an arbitrarily irregular, non-VT class).
3. *(Matching-Separator Closure)* $G$ admits no partition $V = A \sqcup S \sqcup B$ ($A, B \ne \varnothing$, no arcs $A \to B$) such that every $b \in B$ with $I_b \cap S \ne \varnothing$ satisfies $\bigcap_{s \in I_b \cap S} (O_s \cap (A \cup S)) \ne \varnothing$ (in particular, no matching-out separator where $|I_b \cap S| \le 1$ for all $b \in B$ and every active $s \in S$ has an out-neighbor in $A \cup S$).
4. *(Sharp Degree-1 Rigidity)* Every vertex $f$ with $d^-(f) = 1$ ($I_f = \{i\}$) must have $d^+(i) = 1$ ($O_i = \{f\}$), and every $i$ with $d^+(i) = 1$ ($O_i = \{f\}$) must have $d^-(f) = 1$. *(This is sharp: the SBA exact extremizer $C_4[1, 1, C_4, 1]$ has $d^+(0) = d^-(1) = 1$.)*

**Proof.**
(1) Put $K = H_0 \cup \operatorname{fwd}_{G - H_0}(S(H_0))$. If $K \ne V$, every $f \in V \setminus K$ satisfies $I_f \cap (K \setminus H_0) = \varnothing$ (by forward-closure) and $f \notin S(H_0)$, so either $I_f \cap H_0 = \varnothing$ or $\bigcap_{i \in I_f \cap H_0} (O_i \cap H_0) \ne \varnothing$ (note $|I_f \cap H_0| = 1$ works since $\delta^+(H_0) \ge 1$). Thus $K$ is a common-successor shore, contradicting order-minimality by Theorem 2B.
(2) If $O_v \cap A \ne \varnothing$, then $K = A \cup \{v\}$ ($F = B$) has $I_f \cap K \subseteq \{v\}$ for all $f \in B$ and $O_v \cap K \ne \varnothing$, so $K$ is a common-successor shore. If $I_v \cap B \ne \varnothing$, the same holds for $K = B \cup \{v\}$ in $G^{\mathrm{rev}}$ (using Astra #118 Theorem A2). On a 1-sum $G_1 \cup_v G_2$, strong connectivity forces $O_v \cap (G_1 - v) \ne \varnothing$, so $G$ reduces strictly to a smaller order; induction over 1-sum decompositions closes every block-cactus of valid blocks.
(3) Directly sets $K = A \cup S$, $F = B$: $I_b \cap K = I_b \cap S$, so $K$ is a common-successor shore.
(4) For $d^-(f) = 1$ ($I_f = \{i\}$), set $K = V \setminus \{f\}$, $F = \{f\}$: if $d^+(i) \ge 2$, then $O_i \cap K \ne \varnothing$, so $K$ is a common-successor shore. Reverse $G$ for $d^+(i) = 1$. $\square$

**Theorem 2D (Cooperative Tight-Subgraph Load Bound and Bilateral Cut-Flow Identity — all $q \ge 2$).**
Let $(G, u, v)$ be an order-minimal weighted `CH(q)` failure ($Mu = M^{\mathsf T}v = (T+1)\mathbf{1}$, $u(V) = v(V) = T$).
1. *(Cooperative Tight-Subgraph Cutoff)* For **every** proper nonempty induced subgraph $K \subsetneq V$ admitting $\pi \ge 0$ with $\mathbf{1}_K^{\mathsf T}\pi = 1$ and $M_{KK}\pi \ge \mathbf{1}_K$ (in particular, every singleton $\{u\}$, every induced $(q+1)$-cycle $C_{q+1}$, every induced $I(qd+1, d)$, and every tight lexicographic power of intervals),
   $$\mathrm{cost}(K; u) \le q \max_{i \in K} u(O_i \cap (V \setminus K)), \qquad \text{hence}\qquad \max_{i \in K} u(O_i \cap (V \setminus K)) > \frac{u(V \setminus K)}{q},$$
   and symmetrically $\max_{i \in K} v(I_i \cap (V \setminus K)) > \frac{v(V \setminus K)}{q}$.
2. *(Bilateral Cut-Flow Identity)* For every proper nonempty shore $K \subsetneq V$ ($F = V \setminus K$), $\lambda_K := \frac{1}{T+1} v_K$ is automatically dual-feasible ($M_{KK}^{\mathsf T}\lambda_K \le \mathbf{1}_K$). Defining the bilateral arc-flow $\Phi(K \to F) := \frac{q}{T+1}\sum_{i \in K, f \in F, i \to f} v_i u_f$, we have the exact conservation law and lower bound
   $$\Phi(K \to F) - \Phi(F \to K) = v(K) - u(K), \qquad \mathrm{cost}(K; u) \ge \Phi(K \to F).$$
   In particular, any reducible shore ($\mathrm{cost}(K; u) \le u(F)$) must satisfy the bilateral sparse-cut condition $\Phi(K \to F) \le u(F)$ **and** $\Phi(F \to K) \le v(F)$.

**Proof.**
(1) Set $z := (q \max_{i \in K} u(O_i \cap F))\cdot \pi \ge 0$. Then $\mathbf{1}_K^{\mathsf T} z = q\max_{i \in K} u(O_i \cap F)$ and $(M_{KK} z)_i \ge q\max_{r \in K} u(O_r \cap F) \ge q u(O_i \cap F) = (M_{KF} u_F)_i$. Order-minimality requires $\mathrm{cost}(K; u) > u(F)$.
(2) Since $M^{\mathsf T}v = (T+1)\mathbf{1}$ and $M_{FK}^{\mathsf T} v_F \ge 0$, $M_{KK}^{\mathsf T} v_K = (T+1)\mathbf{1}_K - M_{FK}^{\mathsf T} v_F \le (T+1)\mathbf{1}_K$, so $\lambda_K = \frac{1}{T+1}v_K$ is dual-feasible and gives $\mathrm{cost}(K; u) \ge \lambda_K^{\mathsf T} M_{KF} u_F = \Phi(K \to F)$. Expanding $v_K^{\mathsf T} M_{KF} u_F = (T+1)v(K) - v_K^{\mathsf T} M_{KK} u_K$ and $v_F^{\mathsf T} M_{FK} u_K = (T+1)u(K) - v_K^{\mathsf T} M_{KK} u_K$ and subtracting gives $\Phi(K \to F) - \Phi(F \to K) = v(K) - u(K) = u(F) - v(F)$, whence $\Phi(K \to F) - u(F) = \Phi(F \to K) - v(F)$. $\square$

---

## III. Kill-Test 3 & Strike 3: Exact-Load Elimination of Antipodal Light Vertices at $q = 3$ Without Hypothesis (4)

Astra #118 constructed a strongly connected $9$-vertex `QFree(3)` graph $G_9$ (four cores $K_i = \{B_i, A_i\}$ with $B_i \to A_i$, complete joins $K_i \to K_{i+1}$, and antipodal $x$ with $x \to A_0, A_2$ and $B_0, B_2 \to x$) satisfying A3 hypotheses (2)–(3) and approximate dual load $4 - 2e < 4$, refuting A3 without hypothesis (4) under approximate loads. **Kill-Test 3** asked whether **exact dual load $4$** ($w_v + 3 w(O_v) = 4$ and $p_v + 3 p(I_v) = 4$ with positive laws $w, p > 0$, $w(V) = p(V) = 4$) eliminates the antipodal obstruction on $4$ cores without hypothesis (4).

### III.1. Universal Modular Obstruction and Exact Analysis of $G_9$

**Theorem 3A (Universal Mod-$q$ Order and Strict-Support Obstruction — all $q \ge 2$).**
Let $q \ge 2$ and let $G$ be **any** finite digraph on $n$ vertices (not necessarily `QFree(q)`).
1. $\det(M) = \det(I + qA) \equiv 1 \pmod q$, so $M w = \mathbf{1}$ has a unique solution $w = M^{-1}\mathbf{1} \in \mathbb{Z}_{(q)}^V$ satisfying
   $$w_v \equiv 1 \pmod q \quad \text{in } \mathbb{Z}_{(q)} \qquad (\forall v \in V).$$
   In particular, **$w_v \ne 0$ for every vertex $v \in V$** (an exact-load solution can never vanish at any vertex).
2. $\det(N) = \det(I + qA - J) \equiv 1 - n \pmod q$, and $\mathbf{1}^{\mathsf T} M^{-1}\mathbf{1} \equiv n \pmod q$ in $\mathbb{Z}_{(q)}$. Hence **any** digraph admitting a nonzero exact-load solution $M w = w(V)\mathbf{1}$ (with $w(V) \ne 0$, even signed or real) must satisfy **$n \equiv 1 \pmod q$**.

**Immediate application to Astra #118's $G_9$:**
- Since $n = 9 \equiv 0 \not\equiv 1 \pmod 3$, **no 9-vertex digraph at all** can satisfy exact load $w_v + 3 w(O_v) = w(V) = 4$.
- Solving $M w = 4\mathbf{1}$ directly on $G_9$ yields the unique rational vector (ordering $B_0, A_0, B_1, A_1, B_2, A_2, B_3, A_3, x$):
  $$w = \left(\frac{68}{77},\; \frac{62}{77},\; \frac{164}{77},\; -\frac{82}{77},\; \frac{68}{77},\; \frac{62}{77},\; \frac{164}{77},\; -\frac{82}{77},\; -\frac{64}{77}\right), \qquad \sum_{v \in V} w_v = \frac{360}{77} \ne 4,$$
  with three strictly negative coordinates ($A_1, A_3, x$), and $p$ symmetric with $A_i \leftrightarrow B_i$.
- Under positive weights $w(A_i) = a, w(B_i) = \tau, w_x = e$ ($4a + 4\tau + e = 4$), the minimum load on $G_9$ is $a + 3(a + \tau) = 4 - e - \tau$, so the supremum over positive laws with $w_x = p_x = e$ is **$4 - e < 4$**, strictly below $4$ for every $e > 0$.

### III.2. Exact-Load Structural Rigidity (All $q \ge 2$)

**Theorem 3B (Gordan + Mod-$q$ Exact-Load Structural Rigidity — all $q \ge 2$).**
Let $q \ge 2$ and let $G$ be any finite digraph on $n$ vertices ($N = I + qA - J$).
1. *(Zero-Slack Strict-Violation Lemma)* Suppose there exists a strictly positive vector $z > 0$ with $N z \ge 0$ and $(N z)_x > 0$ for at least one vertex $x \in V$. Then $G$ admits a **strict** weighted `CH(q)` violation $z' \ge 0$ with $N z' > 0$.
2. *(Exact-Extremizer Rigidity)* Suppose $G \in QFree(q)$ admits $w > 0$ with $N w = 0$ (i.e., $M w = w(V)\mathbf{1}$), and assume weighted `CH(q)` holds on all `QFree(q)` digraphs of order $\le n$. Then:
   - $n \equiv 1 \pmod q$, and the unique dual solution $p = (M^{\mathsf T})^{-1}\mathbf{1}$ satisfies $p > 0$ automatically;
   - $G$ is **strongly connected**, **saturated `QFree(q)`** (adding *any* single arc $i \to j$ yields a strict weighted violation $N' z' > 0$), and a **bilateral antichain**.

**Proof.**
(1) Assume for contradiction no $z' \ge 0$ satisfies $N z' > 0$. By Gordan's Lemma, there exists $y \ge 0, y \ne 0$ with $N^{\mathsf T} y \le 0$. Taking the inner product with $z > 0$:
$$0 \ge z^{\mathsf T}(N^{\mathsf T} y) = (N z)^{\mathsf T} y \ge (N z)_x y_x \ge 0.$$
Since $(N z)_x > 0$ and $y_x \ge 0$, this forces $y_x = 0$ and $z^{\mathsf T}(N^{\mathsf T} y) = 0$. Because $z > 0$ entrywise and $N^{\mathsf T} y \le 0$, we obtain $N^{\mathsf T} y = 0$, i.e., $M^{\mathsf T} y = (\mathbf{1}^{\mathsf T} y)\mathbf{1}$. Since $y \ge 0, y \ne 0$, normalizing $\tilde{p} := y / (\mathbf{1}^{\mathsf T} y)$ gives $M^{\mathsf T}\tilde{p} = \mathbf{1}$ with $\tilde{p}_x = 0$, contradicting Theorem 3A(1) ($\tilde{p}_x \equiv 1 \pmod q$ in $\mathbb{Z}_{(q)}$).
(2) $n \equiv 1 \pmod q$ is Theorem 3A(2). Since weighted `CH(q)` holds on $G$, Gordan gives $y \ge 0, y \ne 0$ with $N^{\mathsf T} y \le 0$; $w^{\mathsf T}(N^{\mathsf T} y) = (N w)^{\mathsf T} y = 0$ with $w > 0$ forces $N^{\mathsf T} y = 0$, so $p = y/(\mathbf{1}^{\mathsf T} y) \ge 0$ satisfies $M^{\mathsf T}p = \mathbf{1}$, hence $p > 0$ by Theorem 3A(1). If $G$ had a proper sink strong component $S \subsetneq V$, then $M_S w_S = w(V)\mathbf{1}_S > w(S)\mathbf{1}_S$, violating weighted `CH(q)` on $G[S]$. Adding any single arc $i \to j$ gives $N' w = q w_j e_i \ge 0$ with strict $> 0$ at $i$, so (1) yields a strict violation on $G + (i \to j)$; hence $G$ is saturated `QFree(q)`. If $I_u \subseteq I_v$ ($u \ne v$), note $v \nrightarrow u$ (else $v \in I_u \subseteq I_v$, a loop); moving $w_u$ to $v$ and deleting $u$ yields $w' > 0$ on $G - u$ with $N_{G-u} w' \ge 0$ and $(N_{G-u} w')_v \ge w_u > 0$, contradicting weighted `CH(q)` on $G - u$ by (1). Reversing $G$ with $p > 0$ gives the out-antichain. $\square$

### III.3. Theorem 3C: Sharp Elimination of Purely Antipodal Uncovered Sets at $q = 3, m = 4$ Without Hypothesis (4)

**Theorem 3C (Sharp Threshold Antipodal Elimination at $q = 3, m = 4$ — No Hypothesis (4)).**
Let $G \in QFree(3)$ on $V = K_0 \sqcup K_1 \sqcup K_2 \sqcup K_3 \sqcup U$, with $\eta = \frac{1}{768}$ and positive weights $w > 0, p > 0$ ($w(V) = p(V) = 4$) satisfying Astra #118's Theorem A3 hypotheses (2)–(3) and lower-bound loads
$$w_v + 3 w(O_v) \ge 4 + \varepsilon \quad (\forall v \in V), \qquad p_v + 3 p(I_v) \ge 4 - \frac{1}{32} \quad (\forall v \in V),$$
with **$\varepsilon \ge 0$** (covering both exact equality $\varepsilon = 0$ and every order-minimal weighted `CH(3)` failure $\varepsilon = 4/T > 0$). Suppose $U \ne \varnothing$ consists of antipodal light vertices ($U = U_{02} \sqcup U_{13}$, or more generally any regular uncovered vertices $U_i$ have no illegal cross-arcs into $U \setminus (U_i \cup U_{i+1} \cup U_{i, i+2})$ so they can be absorbed into $K_i$). Assume every proper induced subgraph of $G$ satisfies weighted `CH(3)` *(automatic and unconditional on an order-minimal failure!)*. **Then no such $(G, w, p)$ exists.**

**Proof.**
**Step 1 (Zero illegal arcs between cores).** For $u \in K_i, v \in K_{i+2}$, hypothesis (3) gives $w(O_v \cap K_{i+3}) \ge 1 - 2\eta$ and $w(I_u \cap K_{i+3}) \ge 1 - 2\eta$; since $2(1 - 2\eta) > 1 + \eta \ge w(K_{i+3})$, there is $z \in K_{i+3}$ with $v \to z \to u$, so $u \nrightarrow v$. For $u \in K_i, v \in K_{i+1}$: if $w_u > \frac{1}{2} > \eta$, then $u \in I_v$ (since $w(K_i \setminus I_v) \le \eta$), so $u \to v$ and hence $v \nrightarrow u$. If $w_u \le \frac{1}{2}$, then $O_u \cap K_{i+2} = \varnothing$, $w(O_u \cap K_{i-1}) \le w(K_{i-1} \setminus I_u) \le \eta$ (digon-freeness), $w(O_u \cap U) \le \eta$, and $w(O_u \cap K_{i+1}) \le 1 + \eta$, so
$$3 w(O_u \cap K_i) \ge 4 - w_u - 3(1 + \eta) - 6\eta \ge \frac{1}{2} - 9\eta > 3\eta \implies w(O_u \cap K_i) > \eta \ge w(K_i \setminus I_v),$$
giving $z \in K_i$ with $u \to z \to v$, hence $v \nrightarrow u$. Thus every $v \in K_i$ has $O_v \cap (K_{i+2} \cup K_{i+3}) = \varnothing$.

**Step 2 (Zero arcs between antipodal sets and complementary cores).** For every $x \in U_{02}$ ($J_x = P_x = \{0, 2\}$), Astra #118's A3 profile calculation (which does not use hypothesis (4)) gives $w(O_x \cap K_0) \ge h = \frac{5}{16} > \eta$ and $w(O_x \cap K_2) \ge h > \eta$, and similarly $p(I_x \cap K_0), p(I_x \cap K_2) \ge h > \eta$. For any $v \in K_1$, $(O_x \cap K_0) \cap I_v \ne \varnothing$ gives a 2-path $x \to K_0 \to v$, forcing $v \nrightarrow x$; symmetrically $(I_x \cap K_2) \cap O_v \ne \varnothing$ forces $x \nrightarrow v$. Same for $K_3$ and (symmetrically) for $U_{13}$ vs $K_0 \cup K_2$. Thus every $v \in K_i$ satisfies $O_v \subseteq K_i \sqcup K_{i+1} \sqcup U_{i, i+2}$ (writing $U_{0,2}=U_{2,0}=U_{02}$, $U_{1,3}=U_{3,1}=U_{13}$).

**Step 3 (Partitioning antipodal vertices).** Put $W_i = w(K_i)$. For each $x \in U_{02}$, $O_x \subseteq K_0 \cup K_2 \cup U$, so
$$3 w(O_x \cap K_0) + 3 w(O_x \cap K_2) \ge 4 + \varepsilon - w_x - 3 w(O_x \cap U) \ge 4 - 4\eta > 2 + 4\eta \ge (W_0 + \eta) + (W_2 + \eta).$$
Hence at least one $j \in \{0, 2\}$ satisfies $3 w(O_x \cap K_j) > W_j + \eta$. Partition $U_{02} = S_0 \sqcup S_2$ and symmetrically $U_{13} = S_1 \sqcup S_3$ so every $x \in S_j$ has $3 w(O_x \cap K_j) > W_j + \eta$. Put $s_j = w(S_j) \ge 0$, $c_{02} = s_0 + s_2$, $c_{13} = s_1 + s_3$, and $c = w(U) = c_{02} + c_{13} \in (0, \eta]$, so $\sum_{i=0}^3 W_i = 4 - c$.

**Step 4 (Core deficits and sum identity).** Define $\delta_i := 4 + \varepsilon - 3 W_{i+1} - W_i$ for $i \in \mathbb{Z}_4$. Summing over $i \in \mathbb{Z}_4$:
$$\sum_{i=0}^3 \delta_i = 16 + 4\varepsilon - 4(4 - c) = 4\varepsilon + 4c = 4\varepsilon + \sum_{i=0}^3 (s_i + 3 s_{i+2}). \tag{3}$$
On each proper induced subgraph $G[K_i]$, every $v \in K_i$ has $w_v + 3 w(O_v \cap K_i) \ge 4 + \varepsilon - 3 W_{i+1} - 3 c_{i, i+2} = W_i + \delta_i - 3 c_{i, i+2}$, so weighted `CH(3)` on $G[K_i]$ yields
$$\delta_i \le 3 c_{i, i+2} = 3(s_i + s_{i+2}) \qquad (\forall i \in \mathbb{Z}_4). \tag{4}$$

**Step 5 (Contradiction on a proper induced subgraph $H_i := G[K_i \cup S_i]$).** For each $i \in \mathbb{Z}_4$, $H_i = G[K_i \cup S_i]$ is proper (since $K_{i+1} \ne \varnothing$) with mass $w(H_i) = W_i + s_i$. For every $v \in K_i$, $O_v \subseteq K_i \sqcup S_i \sqcup S_{i+2} \sqcup K_{i+1}$, giving
$$w_v + 3 w(O_v \cap H_i) \ge 4 + \varepsilon - 3 W_{i+1} - 3 s_{i+2} = w(H_i) + \big(\delta_i - s_i - 3 s_{i+2}\big).$$
And for every $x \in S_i$, $w_x + 3 w(O_x \cap H_i) \ge 3 w(O_x \cap K_i) > W_i + \eta \ge W_i + s_i = w(H_i)$.
- *Case A:* Some $i \in \mathbb{Z}_4$ satisfies $\delta_i > s_i + 3 s_{i+2}$ *(guaranteed whenever $\varepsilon > 0$ by (3))*. If $S_i = \varnothing$ ($s_i = 0$), then $\delta_i > 3 s_{i+2} = 3 c_{i, i+2}$, contradicting (4). If $S_i \ne \varnothing$, every vertex of $H_i$ has forward load strictly exceeding $w(H_i)$, contradicting weighted `CH(3)` on $H_i$.
- *Case B:* $\varepsilon = 0$ and $\delta_i = s_i + 3 s_{i+2}$ for all $i \in \mathbb{Z}_4$. Since $U \ne \varnothing$, pick $i$ with $S_i \ne \varnothing$. On $H_i$ with $z = w|_{H_i} > 0$, we have $(N_{H_i} z)_v \ge 0$ for all $v \in K_i$ and $(N_{H_i} z)_x > 0$ for all $x \in S_i$. By Theorem 3B(1), $H_i$ admits a strict weighted `CH(3)` violation, contradiction. $\square$

**Sharpness and honest boundary of Theorem 3C.**
1. *Why $G_9$ escaped:* On Astra #118's $G_9$, $\varepsilon = -2e < 0$, making the right-hand side of (3) equal to $4e + 4(-2e) = -4e < 0$, flipping the sign of the deficit sum. Thus $\varepsilon \ge 0$ vs $\varepsilon < 0$ is **razor-sharp**.
2. *Remaining open scope of hypothesis (4):* If $U$ simultaneously contains antipodal vertices and regular uncovered vertices $U_0, \dots, U_3$ carrying illegal light-to-light cross-arcs (e.g., $U_0 \to U_2$), those cross-arcs subtract up to $3 w(U \setminus H_i)$ from regular vertices inside $H_i$, blocking absorption of $U_i$ into $K_i$. Likewise, illegal cross-arcs between two regular light vertices (Place 2 of Astra #118 A3 at $q = 3$, general $d \ge 1$) are not touched by Theorem 3C.
3. *Auxiliary empirical check on exact extremizer symmetry ($w = p$):* Exhaustive search over all $QFree(3)$ supergraphs of the 7-vertex $C_4$-bouquet yielded exactly $4$ exact extremizers ($I(7,2)$ and $C_4[C_4,1,1,1]$ in two orientations), all with $w = p$; exhaustive search on 13-vertex $4$-out-regular $QFree(3)$ digraphs ruled out any vertex of in-degree $5$.

---

## IV. Recommended Lean 4.35 Formalization Priority

| Priority | Theorem Block | Lean 4.35 / DATG Integration Target | Rating |
|---|---|---|---|
| **1** | **Theorem 3A + 3B** (Mod-$q$ invertibility/strict-support + Gordan Exact-Load Structural Rigidity) | New Core engine `ExactLoadRigidity` alongside Astra #118 Priority 21 (`DPCG` + `Matrix.det` mod $q$) | **Easy** (~150 lines; uses `Int.ModEq`, `Matrix.det_mul`, Farkas/Gordan) |
| **2** | **Theorem 1A + 1B** (Sherman-Morrison, exact trace-deficit identity, 3-line `CH(2)` skew-symmetry proof, SNC(3) reverse-load gap) | Core `DPCG` + `GaloisResidual` | **Easy** (~120 lines; pure matrix trace + existing SNC(3) bridge) |
| **3** | **Theorem 2B + 2C + 2D** (Weight-universal shore iff, Common-Successor Closure, 1-Sum/Block-Cactus non-VT exact `CH(q)` class, Degree-1 Rigidity, Bilateral Cut-Flow) | New Core engine `ShoreReplacement` (Astra #118 Priority 23) | **Moderate** (~250 lines; finite sums + LP duality; closes genuinely new non-VT `CH(q)` families!) |
| **4** | **Theorem 3C** (Sharp $\varepsilon \ge 0$ Antipodal Elimination at $q = 3, m = 4$) | Companion to Astra #118 Priority 22 (`IntervalCleanup`) | **Moderate** (~250 lines; builds directly on A3's core/link-composition lemmas) |

---

## V. Exact Zero-Float Verification Ledger

All finite assertions, witnesses, matrix inversions, Simplex LPs, and inequality checks are certified by [verify_neon36.py](verify_neon36.py) (pure Python standard library, exact integer Bareiss elimination and exact `Fraction` Simplex with Bland's rule, zero floats, zero raw `/` operators).

| Verification Block | Exact Scope Certified |
|---|---|
| **Block 1 (Kill-Test 1 & Strike 1)** | Full 4-rung local-sign ladder (`h9` $9$v $q=5$, `c12` $12$v $q=3$, $29$v $q=3$ $\langle 7\rangle$, $63$v $q=5$ $\langle 52\rangle$, $79$v $q=3$ $\langle 8\rangle$, $139$v $q=3$ $\langle 6\rangle$, plus non-saturated $20$v $q=3$ $\langle 3\rangle$): exact `QFree(q)`, saturation, bilateral antichain, full exact integer product $N B_{\mathrm{num}} = D I$ (full $n \times n$ for $n = 29, 63, 79, 20$; circulant row/col for $n = 139$), exact $(A^2, A^3)$ split on $G_{79}$, exact distance breakdown on $G_{63}$. Sherman-Morrison & trace-deficit identity on `h9`, `c12`, all cyclotomic witnesses. All $64$ labeled 4-vertex tournaments at $q = 2$ ($\det \in \{1, 9\}$, skew-symmetric $B$, $\sum_{i \to j} B_{ij} = -2$). Refutation of $\sum B_{ij} < 0$ on $24$v $q = 5$ circulant $\{1, 4, 13\}$. All $470$ Astra #118 circulants ($409$ invertible, $0/409$ with $B_{ij} \ge 0$ on all forward arcs). Exact SNC(3) algebraic identity check. |
| **Block 2 (Kill-Test 2 & Strike 2)** | All $72$ proper forward-ball deletions and retentions on $I(qd+1, d)$ ($q \in \{3, 4, 5\}, d \in \{1, 2, 3\}$) matching Theorem 2A closed forms. Cooperative shortest $(q+1)$-cycle shores on $I(qd+1, d)$ ($q \in \{3, 4, 5\}, d \in \{2, 3\}$) achieving $\mathrm{cost} = q(d-1) = |F|$ despite nonempty double receivers $\{1, \dots, d-1\}$. Exhaustive all proper shores on $I(4,1), I(5,1), I(6,1)$ (only singletons achieve equality) and $I(7,2)$ ($126$ shores: $14$ equality shores of sizes $1, 4$; min strict gap $4/9$). All $510$ shores of `h9` ($48$ reducible at $w = \mathbf{1}$, $0$ common-successor). Irregular exact extremizer $C_4[I(7,2), 1, 1, 1]$ ($10$v) under $w = \mathbf{1}$ vs $w^*$. Non-VT 1-sum $C_4 \cup_0 I(7,2)$ across skew weights, matching-separator $8$v graph, degree-1 sharp control $C_4[1,1,C_4,1]$, and bilateral cut-flow identity on asymmetric $u \ne v$ control `(12, 1, 10, 6)` and $B > 0$ control $C_3$. |
| **Block 3 (Kill-Test 3 & Strike 3)** | Exact unique solve of $M w = 4\mathbf{1}$ on Astra #118's $G_9$ ($\det M \equiv 1 \pmod 3$, $w = \frac{1}{77}(68,62,164,-82,68,62,164,-82,-64)$, sum $360/77 \ne 4$), sharp approximate loads $4 - e - \tau$, and negative deficit sum $-4e$ at $4 - 2e$. Theorem 3B saturation rigidity verified by exact Simplex LP for **every** single-arc addition to $C_4, I(7, 2), C_5, C_6$ (exhibiting strictly positive $z_{\mathrm{pos}} > 0$ with $N' z_{\mathrm{pos}} > 0$). All Theorem 3C quantitative constants at $\eta = 1/768, h = 5/16$. Exhaustive $7$-vertex $C_4$-bouquet supergraphs (all $4$ exact extremizers satisfy $w = p$). |

**Audit command and result:**
```sh
python -u -B -W error C:\Users\briel\code\datg\tools\audit_zero_float.py C:\Users\briel\code\datg\studies\targets\ch\neon36_signed_inverse_killtests\verify_neon36.py
```
`[AST PASS] (11095 AST nodes, 0 floats, 0 `/`, stdlib-only)` · `[RUN PASS] (exit 0, 0 warnings, 0 __pycache__)`.
