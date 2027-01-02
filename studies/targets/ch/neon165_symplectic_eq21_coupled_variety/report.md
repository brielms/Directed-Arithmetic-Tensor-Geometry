# Honest Scorecard

| Status | Result |
|---|---|
| **DISPROVED [Counterexample]** | **Eq. (21) (`∀ i, γ_i = 0`) is unconditionally impossible** under (H1)+(H2) on **every** diameter-$\le q$ $Q\mathrm{Free}(q)$ digraph—and **every** independent twin blowup thereof—having even a single positive-excess row ($\delta_i > 0$), including every vertex-minimal unweighted or weighted $CH(q)$ counterexample (§1, Theorem 1). |
| **PROVED [All-N]** | **Diameter-$\le q$ & Twin-Blowup Collapse (Theorem 1):** At every vertex $i$ whose reverse $q$-ball complement $J_i = \{j : (j, i) \notin A_q\}$ is a singleton $\{i\}$ or independent twin fiber $F_v \ni i$, last-channel kernel updates do **zero** work: $\dim(K_i / (H_P)_i) = \dim(K_i / (H_{P_0})_i) = \dim(K_i / (K_i \cap F_i)) = \gamma_i \ge r_{\mathrm{proj}}(i)$ is identically constant across all invertible updates $P$, and $\gamma_i = 0 \implies r_{\mathrm{proj}}(i) = 0$ (no twin-fiber cycle can form; $i$ itself is a sink of $G_{\mathrm{norm}}$). Sharpness is witnessed on `internal` ($n=8$, internal arc $0 \to 1 \in J_0$) and `C_5` ($\operatorname{diam}=4 > 3$). On a scale-$N$ twin lift of a weighted $CH(q)$ failure, (H2) forces $\sum_i \gamma_i = \Omega(N)$ while full row injectivity forces $\sum_i \gamma_i = \Omega(N^2)$ (§1). |
| **PROVED [All-N]** | **Exact $M$-Invariance & Per-Vertex Decoupled Exact-Sequence Barrier (Theorems 2 & 3):** On $\mathcal{V}^\times(D)$ (more generally whenever $\det B_0 \neq 0$ and $\operatorname{rank}\binom{G}{-D} = rn$), $M = B_0^{-1} C_0$ is invariant under all invertible kernel updates, linearly decouples $(B_0, D) \in \mathcal{B}(M) \times \mathcal{D}(M)$, and uniquely determines $c_{\Phi, i}(E)$ and $c_{\Psi, k}(P_0)$. Astra 164's exact sequence (3) splits **block-diagonally vertex-by-vertex**, yielding $\gamma_i^{(J)} \le c_{\Psi, i}(P_0)$ and $(\gamma')_i^{(J)} \le c_{\Phi, i}(E)$ at **every** vertex $i$ of **every** $Q\mathrm{Free}(q)$ digraph over **any** field and for **any** valid multi-label update set $J$—strictly decoupling and localizing Eq. (4). Combined with Theorem 1 at any $J_i = F_v$, $r_{\mathrm{proj}}^{(J)}(i) \le \gamma_i^{(J)} = \dim(K_i / (H_{P_0})_i) \le c_{\Psi, i}(P_0)$ (and under full row injectivity, $c_{\Psi, i}(P_0) \ge \delta_i + c_{\Phi, i}(E)$). Thus a **single** vertex $i_0$ with $c_{\Psi, i_0}(P_0) = 0$ and (H2) suffices for $CH(q)$—and is simultaneously locally impossible on every $Q\mathrm{Free}(q)$ graph (§2). |
| **PROVED [All-N]** | **Exact $q=3$ Schur-Complement Parametrization, Weakened-(H2) Separation, & Generalized Diagonal-$B_{11}$ Obstruction (Theorem 4):** On $\{B_{12}, D_{21} \text{ invertible}\}$ ($B_{12}=D_{21}=I$), $M$ factors exactly via $M_{11}$ and Schur complements $S_B, S_D$. Weakened (H2) strictly bypasses Cut (7) (proved explicitly on `internal`, `C4(1,1,2,1)`, `C4(2,2,3,2)`), yet diagonal-$B_{11}$ couplings at $q=3$ still obey $c_{\Phi, i} \ge d_3(i) - d_1(i) + r_{\mathrm{proj}}(i)$ and self-paired $B=D=I$ couplings at all $q \ge 3$ hit the diameter-$\le q$ duality $O_i \subseteq L_q^-(i), I_i \subseteq L_q(i)$ (§3.1). |
| **PROVED [All-N]** | **All-$q \ge 3$ Universal Reducibility & Component Splitting of $\mathcal{V}^\times(D)$ (Theorem 5):** On the explicit $Q\mathrm{Free}(q)$ family $D_q = C_{q+1}(2, 1, 2, 1, \dots, 1)$ ($n = q+3$, satisfying **every** local minimality condition at $v_1$: $J_{v_1} = \{v_1\}$, $\delta(v_1) = \delta^-(v_1) = q-2 > 0$, bilateral proper-subset Hall (13), global Two-Copy matching (8)), over **every** field $F$, the Zariski-open sets $\mathcal{U}_1(v_1) = \{c_{\Psi, v_1} = 0\}$ and $\mathcal{U}_2(v_1) = \{r_{\mathrm{proj}}(v_1) \ge 1\}$ inside $\mathcal{W}_q = \{c_{\Phi, v_1} = 0\} \cap \mathcal{V}^\times_{\mathrm{diag}}(D_q)$ are **both nonempty** (explicit $\{0, 1, -1\}$ witnesses over $\mathbb{Z}$) and **disjoint** by Theorem 3. Hence $\mathcal{W}_q$ and $\mathcal{V}^\times(D_q)$ are **reducible** ($\ge 2$ components for all $q \ge 3$; $\ge 4$ components on $D_3 = C_4(2,1,2,1)$ via $4$ pairwise-disjoint open witnesses) (§3.2). |
| **PROVED [All-N]** | **Closure of Both Remaining Loopholes (Theorems 6 & 7):** (i) Multi-label update sets $J \subseteq \{1,\dots,r\}$ are uniquely forced to $J = \{r\}$ in `#79`, and even on modified/replicated tables leave Theorem 3 and Theorem 5 intact (§4.1). (ii) No block-upper-triangular algebra $B_{m_1,\dots,m_s}$ ($s \ge 2$) or non-semisimple acyclic quiver algebra $FQ/I$ is Frobenius; embedded in $(M_m, \operatorname{tr})$, its Jacobson radical $J$ is simultaneously invisible to $\det_{mn}$ and trace-orthogonal to $Z$ ($J \subseteq W_j^\perp$). Extending Astra 164 §8's log-Hessian volume inequality to **every** finite-dimensional semisimple algebra $A = \prod_\alpha M_{m_\alpha}(\overline{F})$ classifies all full-span telescoping tables as constant-basis-conjugated factor-split potential filtrations; every solution fails either via strict internal-row shortage on $C_{q+1}$ ($\Delta_\alpha \ge 1$) or via per-factor `#77` sinks and perturbed-weight non-surjectivity ($\Delta_\alpha = 0$). Exhaustion of all $4^{12}$ non-full-span $M_2(F)$ matrix-unit tables at $q=3$ confirms $0$ viable survivors (§4.2). |
| **OPEN [Exact Obstruction]** | **Unrestricted $CH(3)$ and $CH(q)$.** **Strategic Verdict:** The Multichannel Trace-Symplectic Distance-Channel program (`#78`–`#79` and its coefficient-algebra generalizations) is **structurally blocked** from closing $CH(3)$ or $CH(q)$ by the local component-splitting barrier (Theorems 1, 3, 5) and algebraic rigidity (Theorems 6, 7). Any viable route to $CH(q)$ must leave linear Boolean-support trace duality and exploit **global positivity / nonnegative-cone / walk-multiplicity structure** (§5). |

---

# Directed Arithmetic Tensor Geometry · Neon 165

This study settles the remaining algebraic frontier left open by [Astra 164](../astra164_symplectic_distance_channel_ch/report.md) on Equation (21), the coupled variety $\mathcal{V}(D)$, and the Multichannel Symplectic Distance-Channel program for Caccetta–Häggkvist ($CH(3)$ and general $CH(q)$, $q \ge 3$). All proofs are self-contained and verified computationally without floating-point arithmetic in [verify_neon165.py](verify_neon165.py). No `.lean` files were edited.

We follow Astra 164's notation verbatim: $q \ge 3$, $r = q - 1$, $V$ finite nonempty with $|V| = n$, $D = (V, A)$ a $Q\mathrm{Free}(q)$ digraph, positive balls $A_1 \subseteq \cdots \subseteq A_q$ ($A_q \cap I = \varnothing$), reflexive balls $B_j = I \cup A_j$ ($B_0 = I$, $B_k = \varnothing$ for $k < 0$), layers $L_j = A_j \setminus A_{j-1}$ with $d_j(i) = |L_j(i)|$, row excess $\delta_i = q d_1(i) - |A_q(i)|$, and reverse quantities $A_j^-, L_j^-, d_j^-, \delta_i^- = q d_1^-(i) - |A_q^-(i)|$. With $N = rn$, $B_{aj} = P^a_{o,j}$, $C_{aj} = P^a_{e,j}$, $D_{jb} = E^b_{o,j}$, $G_{jb} = E^b_{e,j}$, the coupled variety is
$$
\mathcal{V}(D) := \bigl\{(P_0, E) \text{ supported on } D : B G = C D\bigr\}, \qquad
\mathcal{V}^\times(D) := \bigl\{(P_0, E) \in \mathcal{V}(D) : \det B_0 \neq 0,\ \det D \neq 0\bigr\},
$$
and $\mathcal{V}^\times_{\mathrm{diag}}(D) \subseteq \mathcal{V}^\times(D)$ is the open subset where every $r \times r$ diagonal vertex pivot $\operatorname{diagVertexBlock}(P_0, t) = (B_{aj}(t, t))_{a,j=1}^r$ is invertible. Recall the three hypotheses from the frontier:
- **(H1)** $(P_0, E) \in \mathcal{V}(D)$ with invertible $B_0$ and invertible diagonal vertex pivots $\operatorname{diagVertexBlock}(P_0, t)$ for all $t \in V$;
- **(H2)** at every positive-excess row ($\delta_i > 0$), at least one $x = (u, v) \in K_i = \ker \Phi_E|_{X_i}$ has nonzero normalized last projection $(u B_0^{-1})_{i, (r, *)} \neq 0$ (equivalently $r_{\mathrm{proj}}(i) := \dim\{(u B_0^{-1})_{i, (r, *)} : x \in K_i\} \ge 1$);
- **(H3)** $\sum_{i \in V} \gamma_i < n$, i.e. $\exists i \in V$ with $\gamma_i = 0$ (weakening Astra 164 Eq. (21), which asks $\forall i,\ \gamma_i = 0$).

---

## 1. Exact Anatomy of $\gamma_i$, Diameter-$\le q$ & Twin-Blowup Collapse, and Scaling

By `minimal_counterexample_diam_le_q` ([SecondSubdiagonalAndSchur.lean](../../../../DATG/Targets/CH/SecondSubdiagonalAndSchur.lean)), every vertex-minimal counterexample $D$ to unweighted or weighted $CH(q)$ has directed diameter $\le q$, so $A_q^-(i) = V \setminus \{i\}$ and $J_i := \{j \in V : (j, i) \notin A_q\} = \{i\}$ for every $i \in V$. On any independent twin blowup $\widetilde{D}$ of such a digraph (each $v \in V(D)$ replaced by an independent fiber $F_v$ of size $w_v \ge 1$ with complete joins along arcs of $D$), walks between distinct fibers lift with length $\le q$ while positive walks within a single fiber project to closed walks in $D$ of length $\ge q + 1$; hence $J_{\tilde{i}} = F_v$ for every $\tilde{i} \in F_v$.

Both cases satisfy the following **independent-twin-fiber** condition at vertex $i$:
$$
\text{(T1)}\ \ J_i \cap A_1(i) = \varnothing, \qquad
\text{(T2)}\ \ \forall t \in J_i,\ \forall k \in J_i \setminus \{t\},\ (k, t) \notin A_r,\quad
\text{and}\quad \forall k \notin J_i,\ \forall a < r,\ (k, i) \notin A_{a+1} \implies (k, t) \notin A_a.
$$
(For $J_i = \{i\}$, both (T1) and (T2) hold vacuously; for $J_i = F_v$ in a twin blowup of a diameter-$\le q$ $Q\mathrm{Free}(q)$ digraph, (T1) holds because $F_v$ is independent, $(k, t) \notin A_q \supseteq A_r$ for distinct twins $k, t \in F_v$, and $A_m^-(t) = A_m^-(i)$ for all $k \notin F_v$ because twins share identical in-neighborhoods.)

### Theorem 1 (Diameter-$\le q$ & Twin-Blowup Collapse of $\gamma_i$)
Let $D$ be any finite $Q\mathrm{Free}(q)$ digraph ($q \ge 3$), $F$ any field, and $(P_0, E) \in \mathcal{V}(D)$ satisfy **(H1)** (no invertibility hypothesis on $D = E_o$ is needed!). Let $i \in V$ be any vertex whose complement $J_i = \{j : (j, i) \notin A_q\}$ satisfies **(T1)–(T2)** (in particular, any vertex of a diameter-$\le q$ digraph or its twin blowup). Write $F_i = \langle p_{a, k} : a < r,\ (k, i) \notin A_{a+1} \rangle$ and $F_i^{\notin J_i} = \langle p_{a, k} : a < r,\ k \notin J_i,\ (k, i) \notin A_{a+1} \rangle$. Then:

1. **Exact Basis Annihilation on $J_i$:** For every subset $S \subseteq J_i$,
   $$
   K_i \cap \bigl(F_i + \langle p_{r, t} : t \in S \rangle\bigr) \;=\; K_i \cap F_i^{\notin J_i} \;=\; K_i \cap F_i.
   $$
2. **Total Collapse of Kernel Updates:** Every invertible last-channel update $P = P_0 + \Delta$ achieves the **identical** base-point quotient dimension at row $i$:
   $$
   r_{\mathrm{proj}}(i) \;\le\; \dim\bigl(K_i / (K_i \cap F_i)\bigr) \;=\; \dim\bigl(K_i / (H_{P_0})_i\bigr) \;=\; \gamma_i.
   $$
   Under full row injectivity at $i$, $K_i \cap F_i = 0$ and $\gamma_i = \dim K_i = \delta_i + c_{\Phi, i}(E)$.
3. **Zero-Collapse & Impossibility of Eq. (21):**
   $$
   \gamma_i = 0 \;\iff\; K_i \subseteq F_i^{\notin J_i} \;\implies\; \forall x = (u, v) \in K_i,\ (u B_0^{-1})_{i, (r, *)} = 0 \quad \bigl(\text{i.e. } r_{\mathrm{proj}}(i) = 0\bigr).
   $$
   In particular, **no cycle of $G_{\mathrm{norm}}$ can form inside $J_i = F_v$** when $\gamma_i = 0$: vertex $i$ itself has out-degree $0$ in $G_{\mathrm{norm}}$. Consequently, **Eq. (21) (`∀ i, γ_i = 0`) is unconditionally incompatible with (H1)+(H2)** on every diameter-$\le q$ $Q\mathrm{Free}(q)$ digraph—and every independent twin blowup thereof—having even a single row with $\delta_i > 0$.
4. **Single-Vertex Sufficiency & Twin-Blowup Scaling:** Conversely, on any such digraph under (H1)+(H2), **$\exists i \in V$ with $\gamma_i = 0$** (in particular $\sum_{i \in V} \gamma_i < n$) immediately forces $\delta_i \le 0$, proving $CH(q)$. On a scale-$N$ twin blowup $\widetilde{D}_N$ of a weighted strict shell failure ($\tilde{n} = N w(V)$ vertices), (H1)+(H2) forces $\sum_i \gamma_i \ge \tilde{n} = \Omega(N)$, whereas (H1) + full row injectivity forces
   $$
   \sum_{\tilde{i} \in V(\widetilde{D}_N)} \gamma_{\tilde{i}} \;=\; \sum_{\tilde{i}} \dim K_{\tilde{i}} \;\ge\; \sum_v (N w_v) \cdot N\bigl(q w(O_v) - w(A_q(v))\bigr) \;=\; \Omega(N^2).
   $$

**Proof.**
*(1)* Take any $x \in K_i \cap (F_i + \langle p_{r, t} : t \in S \rangle)$. Since $B_0$ is invertible, the $rn$ rows $\{p_{a, k}\}$ of $[B_0\ C_0]$ are linearly independent, so $x$ admits a unique expansion
$$
x \;=\; \sum_{a < r,\ (k, i) \notin A_{a+1}} \alpha_{a, k}\, p_{a, k} \;+\; \sum_{t \in S} \alpha_{r, t}\, p_{r, t},
$$
where $\alpha_{a, k} = (u B_0^{-1})_{i, (a, k)}$ and $\alpha_{r, u} = 0$ for all $u \notin S$. Fix any $t \in J_i$ and restrict both sides to the $r$ odd coordinates at vertex $t$, i.e. slots $(j, t)$ for $1 \le j \le r$.
- On the left-hand side: $x \in K_i \subseteq X_i$ has odd entries supported in $A_1(i)$. By (T1), $t \notin A_1(i)$, so $(x_o)_{*, t} = 0$.
- On the right-hand side: for any basis vector $p_{a, k}$ appearing in the sum with $k \neq t$, its odd entry in slot $(j, t)$ is supported on $B_{a+1-j}(k, t)$. Since $k \neq t$, this requires $(k, t) \in A_{a+1-j}$.
  - If $k \in J_i \setminus \{t\}$, then $a + 1 - j \le r$ and (T2) gives $(k, t) \notin A_r$, so $(p_{a, k})_{o, (*, t)} = 0$.
  - If $k \notin J_i$, then $p_{a, k}$ can appear only with $a < r$ and $(k, i) \notin A_{a+1}$; since $a + 1 - j \le a$, (T2) gives $(k, t) \notin A_a$, so again $(p_{a, k})_{o, (*, t)} = 0$.

Therefore ONLY the diagonal-vertex rows $p_{1, t}, \dots, p_{r, t}$ contribute to the odd coordinates at $t$:
$$
0 \;=\; (x_o)_{*, t} \;=\; \bigl(\alpha_{1, t}, \dots, \alpha_{r, t}\bigr) \cdot \operatorname{diagVertexBlock}(P_0, t)
$$
(putting $\alpha_{r, t} = 0$ if $t \notin S$). Invertibility of $\operatorname{diagVertexBlock}(P_0, t)$ forces $\alpha_{1, t} = \cdots = \alpha_{r, t} = 0$ for every $t \in J_i$. Thus $x \in F_i^{\notin J_i}$, proving (1).

*(2)* At the base point $P_0$, $(\operatorname{im} L_{P_0})_i = F_i + \langle p_{r, t} : t \in J_i \rangle$. Taking $S = J_i$ in (1) gives $(H_{P_0})_i = K_i \cap (\operatorname{im} L_{P_0})_i = K_i \cap F_i$. By Astra 164 Eq. (6), $\gamma_i = \max_P \dim(K_i / (H_P)_i) \ge \dim(K_i / (H_{P_0})_i) = \dim(K_i / (K_i \cap F_i))$, while taking $S = \varnothing$ in Astra 164 Eq. (5) gives the matching upper bound $\gamma_i \le \dim((F_i + K_i) / F_i) = \dim(K_i / (K_i \cap F_i))$. Every vector in $K_i \cap F_i$ has $\alpha_{r, *} = 0$, so $K_i \cap F_i \subseteq \ker(\operatorname{proj}_{(r, *)}|_{K_i})$ and $\dim(K_i / (K_i \cap F_i)) \ge r_{\mathrm{proj}}(i)$. Under full row injectivity at $i$, $\ker(\operatorname{proj}_{(r, *)}|_{K_i}) = 0$, so $K_i \cap F_i = 0$ and $\gamma_i = \dim K_i = \delta_i + c_{\Phi, i}(E)$.

*(3)–(4)* Follow immediately from (1)–(2): $\gamma_i = 0 \iff K_i \subseteq F_i^{\notin J_i} \implies r_{\mathrm{proj}}(i) = 0$. On $\widetilde{D}_N$, each twin $\tilde{i} \in F_v$ has $J_{\tilde{i}} = F_v$ satisfying (T1)–(T2), so summing $\gamma_{\tilde{i}} \ge 1$ under (H2) gives $\Omega(N)$ and summing $\gamma_{\tilde{i}} = \dim K_{\tilde{i}} \ge \delta_{\tilde{i}}$ under full row injectivity gives $\Omega(N^2)$. $\square$

### Sharpness & Concrete Benchmarks
Both hypotheses of Theorem 1 are **exact**:
1. **Sharpness of (T1) (`internal`, $n = 8$):** Balanced $C_4$ blowup of fiber size $2$ plus one internal arc $0 \to 1$. Here $\delta = (2, 0, \dots, 0)$, $J_0 = \{0, 1\}$, and $1 \in J_0 \cap A_1(0)$ violates (T1). Under self-paired $B = D = I$, $c_\Phi = c_\Psi = 0$, **$\gamma_i = 0$ for all $i$** (Eq. (21) holds!), and **(H2) holds at row $0$** (the edge $0 \to 1$ in $G_{\mathrm{norm}}$ lands at the zero-excess sink $1$).
2. **Sharpness of diameter $\le q$ (`C_5`, $\operatorname{diam} = 4 > 3$):** With $B = D = I, C = G = 0$ over $\mathbb{Q}$, $\dim(K_i / (H_{P_0})_i) = 0 < 1 = \gamma_i \le 2 = c_{\Psi, i}(P_0)$ for every $i \in \mathbb{Z}/5$, so updates strictly increase $\dim(K_i / (H_P)_i)$ when $\operatorname{diam}(D) > q$.

Exact values measured in [verify_neon165.py](verify_neon165.py) across $16$ strongly connected $Q\mathrm{Free}(3)$ digraphs (seed `165`, $p = 1000003$; `B=D=I` denotes generic self-paired $M_{aj} \in B_{\min(a, j)}$ and `TC(8)` denotes Astra 164's Two-Copy Eq. (8)):

| $Q\mathrm{Free}(3)$ Graph | $n$ | `B=D=I`: $(c_\Phi, c_\Psi, \sum\gamma_i)$ | `B=D=I` (H2) | `TC(8)`: $(c_\Phi, c_\Psi, \sum\gamma_i)$ | `TC(8)` Row Inj |
|---|---:|---|---|---|:-:|
| $C_4$ | 4 | $(0, 0, 0)$ | True | $(4, 8, 4)$ | True |
| $C_5$ | 5 | $(0, 0, 0)$ | True | $(5, 10, 5)$ | True |
| $I(7, 2)$ | 7 | $(0, 0, 0)$ | True | $(14, 28, 14)$ | True |
| $C_4(1, 1, 2, 1)$ | 5 | $(2, 2, 1)$ | **True** | $(7, 12, 7)$ | True |
| $D_3 = C_4(2, 1, 2, 1)$ | 6 | $(4, 4, 0)$ | **False** | $(12, 18, 10)$ | True |
| $C_4(2, 2, 3, 2)$ | 9 | $(4, 4, 2)$ | **True** | $(22, 40, 22)$ | True |
| $C_4(1, 2, 4, 8)$ | 15 | $(42, 44, 24)$ | True | $(68, 90, 54)$ | False |
| `internal` | 8 | $(0, 0, 0)$ | **True** | $(16, 32, 16)$ | False |
| `C4xTT3` | 12 | $(0, 0, 0)$ | **True** | $(36, 72, 36)$ | False |
| $C_{15}(1, 2, 9)$ | 15 | $(30, 30, 0)$ | True | $(75, 120, 45)$ | True |
| $C_4 \times C_3$ | 12 | $(24, 24, 0)$ | True | $(48, 72, 24)$ | True |
| $C_{13}(1, 3, 4)$ | 13 | $(39, 39, 0)$ | True | $(78, 117, 39)$ | True |
| `strong_orient_0..3` | 10–13 | $(12..36, 14..37, 3..8)$ | True | $(30..68, 50..106, 26..43)$ | False/True |

Notice that on $C_4(1, 1, 2, 1)$ ($n = 5$) and $C_4(2, 2, 3, 2)$ ($n = 9$), `B=D=I` ALREADY satisfies **(H1)+(H2)+(H3)** with $c_\Phi + c_\Psi = n - 1 < n$ and $\sum \gamma_i < n$ (even though full row injectivity fails!). On `C4(N, N, 2N, N)` ($N = 1, 2, 3$), the positive-excess fiber $F_1$ achieves $\sum_{i \in F_1} \gamma_i = N^2$ under `B=D=I` and $3 N^2 \ge 2 N^2$ under `TC(8)` (exact quadratic growth).

---

## 2. Exact $M$-Invariance & The Per-Vertex Decoupled Exact-Sequence Barrier

We now expose the fundamental linear-algebraic identity governing $\mathcal{V}^\times(D)$ across **all** $Q\mathrm{Free}(q)$ digraphs.

### Theorem 2 (Exact $M$-Invariance & Linear Decoupling)
Let $(P_0, E) \in \mathcal{V}(D)$ satisfy $\det B_0 \neq 0$ and $\operatorname{rank}\binom{G}{-D} = N = rn$ (which holds throughout $\mathcal{V}^\times(D)$, and automatically whenever $\Phi_E$ is surjective on a sourceless digraph). Put $M := B_0^{-1} C_0$ (so $M = G D^{-1}$ on $\mathcal{V}^\times(D)$). Then:
1. **Linear Decoupling:** For fixed $M \in M_N(F)$, the fiber of $\mathcal{V}^\times(D)$ over $M$ is the direct product of two completely independent Zariski-open subsets of linear subspaces:
   $$
   \mathcal{B}(M) := \{B \in \operatorname{supp}(B) : B M \in \operatorname{supp}(C)\}, \qquad
   \mathcal{D}(M) := \{D \in \operatorname{supp}(D) : M D \in \operatorname{supp}(G)\}.
   $$
2. **Update Invariance of $M$:** Every kernel vector $x = (u, v) \in K = \ker \Phi_E|_X$ lies in $\ker\binom{G}{-D} = \operatorname{rowspace}[B_0\ C_0]$, hence satisfies $v = u M$. Consequently, for **every** invertible update $P = P_0 + \Delta$ by rows of $K$ (for any update label set $J$), $B_P^{-1} C_P = M$ is **identically constant**.
3. **Pure $M$-Rank Formulas for $c_{\Phi, i}$ and $c_{\Psi, k}$:** Let $M_i^{\mathrm{row}}$ be the submatrix of $M$ with rows $\{1, \dots, r\} \times O_i$ and columns $\{(j, v) : v \notin A_j(i)\}$, and let $M_k^{\mathrm{col}}$ be the submatrix of $M$ with columns $\{1, \dots, r\} \times I_k$ and rows $\{(a, u) : u \notin A_a^-(k)\}$. Then for every $i, k \in V$ and every invertible update $P$:
   $$
   c_{\Phi, i}(E) \;=\; |A_q(i)| - d_1(i) - \operatorname{rank}(M_i^{\mathrm{row}}), \qquad
   c_{\Psi, k}(P) \;=\; c_{\Psi, k}(P_0) \;=\; |A_q^-(k)| - d_1^-(k) - \operatorname{rank}(M_k^{\mathrm{col}}).
   $$

**Proof.**
Since $\operatorname{rank}[B_0\ C_0] = N$, $\operatorname{rank}\binom{G}{-D} = N$, and $[B_0\ C_0]\binom{G}{-D} = 0$, we have $\ker_{\mathrm{left}}\binom{G}{-D} = \operatorname{rowspace}[B_0\ C_0] = \{(u, uM) : u \in F^N\}$. Hence $x = (u, v) \in K_i \iff u \in (F^{O_i})^r$ and $(uM)_j$ vanishes outside $A_j(i)$ for all $j$, i.e. $u M_i^{\mathrm{row}} = 0$. Thus $\dim K_i = r d_1(i) - \operatorname{rank}(M_i^{\mathrm{row}})$, and rank-nullity on $\Phi_i : X_i \to Z_i$ gives $c_{\Phi, i}(E) = \dim K_i - \delta_i = r d_1(i) - (q d_1(i) - |A_q(i)|) - \operatorname{rank}(M_i^{\mathrm{row}}) = |A_q(i)| - d_1(i) - \operatorname{rank}(M_i^{\mathrm{row}})$. For any invertible update $P = P_0 + \Delta$ with rows of $\Delta$ in $K$, each added row has the form $(u, uM)$, so $[B_P\ C_P] = [B_P\ B_P M]$, proving $B_P^{-1} C_P = M$. Finally, for $y = (y_o, y_e) \in X_{*, k}$, $\Psi_P(y) = B_P(y_e - M y_o)$, so invertibility of $B_P$ gives $\ker(\Psi_P|_{X_{*, k}}) \cong \ker(M_k^{\mathrm{col}})$ and $c_{\Psi, k}(P) = |A_q^-(k)| - d_1^-(k) - \operatorname{rank}(M_k^{\mathrm{col}})$, independent of $P$. $\square$

### Theorem 3 (Per-Vertex Decoupled Exact Sequence & Single-Vertex Barrier)
Let $D$ be **any** finite $Q\mathrm{Free}(q)$ digraph ($q \ge 3$, arbitrary diameter), $F$ **any** field, and $(P_0, E) \in \mathcal{V}(D)$ satisfy $\det B_0 \neq 0$ and $\operatorname{rank}\binom{G}{-D} = N$ (in particular, any point of $\mathcal{V}^\times(D)$). Let $J \subseteq \{1, \dots, r\}$ be **any** update label set satisfying `#78`'s update-support condition $[X, X] \subseteq Z_a$ for all $a \in J$ (in particular $J = \{r\}$). Then:

1. **Per-Vertex Exact-Sequence Splitting:** For every invertible $J$-update $P$ and every vertex $i \in V$, the trace pairing $\theta_i : Z_{*, i} \to (K_i / (H_P)_i)^*$ defined by
   $$
   \theta_i(z)([x]) := \operatorname{tr}\bigl((u B_P^{-1}) z\bigr) \;=\; \sum_{a=1}^r \sum_{k \in V} (u B_P^{-1})_{i, (a, k)}\, z_{a; k, i}
   $$
   is well-defined, **surjective**, and satisfies $\Psi_P(X_{*, i}) \subseteq \ker(\theta_i)$. Consequently, for **every single vertex $i \in V$ individually**:
   $$
   \gamma_i^{(J)} \;\le\; c_{\Psi, i}(P_0).
   $$
   By transpose duality $(P_0, E) \mapsto (E^\top, P_0^\top)$ on $D^{\mathrm{rev}}$ (on $\mathcal{V}^\times(D)$), simultaneously $(\gamma')_i^{(J)} \le c_{\Phi, i}(E)$ for every $i \in V$. (Summing over $i$ strictly decouples Astra 164 Eq. (4) $g + g' \le c_\Phi + c_\Psi$ into $\max_P g \le c_\Psi$ and $\max_E g' \le c_\Phi$ vertex-by-vertex.)

2. **Single-Vertex Collapse Chain & Sharp $CH(q)$ Criterion:** At every vertex $i \in V$ where $J_i = \{j : (j, i) \notin A_q\}$ satisfies **(T1)–(T2)** (in particular **every** vertex of any diameter-$\le q$ digraph or twin blowup) and $\operatorname{diagVertexBlock}(P_0, t)$ is invertible for all $t \in J_i$:
   $$
   r_{\mathrm{proj}}^{(J)}(i) \;\le\; \dim\bigl(K_i / (K_i \cap F_i^{(J)})\bigr) \;=\; \dim\bigl(K_i / (H_{P_0})_i\bigr) \;=\; \gamma_i^{(J)} \;\le\; c_{\Psi, i}(P_0).
   $$
   Under full row injectivity at $i$, $c_{\Psi, i}(P_0) \ge \delta_i + c_{\Phi, i}(E)$. Therefore:
   - **(Sufficiency for $CH(q)$):** On a diameter-$\le q$ digraph (or twin blowup), **just one** vertex $i_0$ with $c_{\Psi, i_0}(P_0) = 0$ under (H1)+(H2) forces $\delta_{i_0} \le 0$—requiring **no** surjectivity of $\Phi_E$, **no** global $c_\Psi = 0$, **no** updates, and **no** alternating trace-rank bound $\rho(L) \le \rho(T)$.
   - **(Local Impossibility Flip-Side):** At **every** vertex $i_0$ with $J_{i_0} = F_v$ of **every** $Q\mathrm{Free}(q)$ digraph $D$—regardless of whether $D$ passes or fails $CH(q)$!—the two subsets $\{c_{\Psi, i_0}(P_0) = 0\}$ and $\{r_{\mathrm{proj}}^{(J)}(i_0) \ge 1\}$ are **unconditionally disjoint** inside $\mathcal{V}^\times_{\mathrm{diag}}(D)$.

**Proof.**
*(1)* Extend scalars to $\overline{F}$ if $F$ is finite (all dimensions are invariant under field extension). Let $P$ be any invertible $J$-update of $P_0$. For $x = (u, v) \in K_i$, row $i$ is the only nonzero row of $u$ and hence of $U := u B_P^{-1}$. If $x \in (H_P)_i = X_i \cap (\operatorname{im} L_P)_i$, then $x = L_P(U')$ for some $U' \in R = Z^\perp$; comparing odd blocks gives $U' = u B_P^{-1} = U \in Z^\perp$, so $\operatorname{tr}(U z) = 0$ for all $z \in Z_{*, i}$. Thus $\theta_i$ descends to $Z_{*, i} \to (K_i / (H_P)_i)^*$.

To prove surjectivity of $\theta_i$: if $x = (u, v) \in K_i$ satisfies $\theta_i(z)([x]) = 0$ for all $z \in Z_{*, i}$, then for **every** $z \in Z = \bigoplus_{j \in V} Z_{*, j}$, decomposing by columns yields $\operatorname{tr}(U z) = \operatorname{tr}(U z^{(i)}) = 0$ (because $U$ is supported solely in row $i$). Hence $U \in Z^\perp = R$. By Theorem 2(2), $v = u M = u B_P^{-1} C_P = U C_P$, so $x = (U B_P, U C_P) = L_P(U) \in (H_P)_i$. By finite-dimensional duality, $\theta_i$ is surjective.

To prove $\Psi_P(X_{*, i}) \subseteq \ker(\theta_i)$: for any $y \in X_{*, i}$ and any $a \in \{1, \dots, r\}$, $[P^a, y] \in Z_a$ (for $a \notin J$ by support of $P_0$; for $a \in J$ by $[P_0^a, y] \in Z_a$ and $[X, X] \subseteq Z_a$), and $[P^a, y]$ is supported solely in column $i$, so $\Psi_P(y) \in Z_{*, i}$. For any $x = (u, v) \in K_i$ with $U = u B_P^{-1}$ (so $x = \widetilde{L}_P(U)$):
$$
\theta_i(\Psi_P(y))([x]) \;=\; \sum_{a=1}^r \operatorname{tr}\bigl(U_a [P^a, y]\bigr) \;=\; \sum_{a=1}^r \operatorname{tr}\bigl([U_a P^a, y]\bigr) \;=\; \operatorname{tr}\bigl([x, y]\bigr) \;=\; \omega(x, y) \;=\; 0,
$$
because $x, y \in X$ and $X$ is isotropic! Thus $\theta_i$ factors through a surjection $Z_{*, i} / \Psi_P(X_{*, i}) \twoheadrightarrow (K_i / (H_P)_i)^*$. Taking dimensions and using Theorem 2(3) ($c_{\Psi, i}(P) = c_{\Psi, i}(P_0)$ for all invertible $P$) gives $\dim(K_i / (H_P)_i) \le c_{\Psi, i}(P_0)$. Taking a generic $J$-update $P$ over $\overline{F}$ achieving $\gamma_i^{(J)}$ (Astra 164 Eq. (6) & §3.2) yields $\gamma_i^{(J)} \le c_{\Psi, i}(P_0)$.

*(2)* Follows directly by combining (1) with Theorem 1 (and its multi-label extension in §4.1 below). $\square$

---

## 3. Exact $q = 3$ Schur Parametrization & All-$q \ge 3$ Universal Component Splitting

### 3.1 Exact Block Algebra at $q = 3$, Weakened (H2), and Diagonal-$B_{11}$ / Self-Paired Obstructions

At $q = 3$ ($r = 2$), $B_{12} \in B_0$ and $D_{21} \in B_0$ are **diagonal**. On the Zariski-open chart where $B_{12}$ and $D_{21}$ are invertible, rescaling row-block $1$ of $[B\ C]$ by $B_{12}^{-1}$ and column-block $1$ of $\binom{G}{-D}$ by $D_{21}^{-1}$ normalizes $B_{12} = I$ and $D_{21} = I$ without changing $M$ or any support space.

#### Theorem 4 (Exact $q = 3$ Schur-Complement Parametrization & Diagonal Obstructions)
1. **Exact Schur Factorization on $\{B_{12} = D_{21} = I\}$:** Define the Schur complements $S_B := B_{21} - B_{22} B_{11} \in B_2$ and $S_D := D_{12} - D_{11} D_{22} \in B_2$. Then $\det B \neq 0 \iff \det S_B \neq 0$, $\det D \neq 0 \iff \det S_D \neq 0$, $\operatorname{diagVertexBlock}(P_0, i)$ is invertible $\iff S_B(i, i) \neq 0$, and $BG = CD$ holds if and only if:
   - $B_{11}, C_{11}, C_{12}, D_{11}, G_{11}, G_{21} \in B_1$ satisfy $C_{11} D_{11} + C_{12} = B_{11} G_{11} + G_{21}$ (equivalently $(C_{11} D_{11} - B_{11} G_{11})|_{L_2} = 0$, which determines $G_{21} \in B_1$ from free $C_{12} \in B_1$);
   - $B_{22}, D_{22} \in B_1$ are free, $S_B, S_D \in B_2$ are invertible, and $M_{11} \in M_n(F)$ satisfies the four linear support conditions
     $$
     S_B M_{11} \in B_2, \quad S_B(G_{11} - M_{11} D_{11}) \in B_2, \quad M_{11} S_D \in B_2, \quad (C_{11} - B_{11} M_{11}) S_D \in B_2.
     $$
   In these coordinates, $M$ factors identically as
   $$
   M \;=\; \begin{pmatrix} 0 & G_{11} \\ C_{11} & C_{12} - B_{11} G_{11} \end{pmatrix} + \begin{pmatrix} I \\ -B_{11} \end{pmatrix} M_{11} \begin{pmatrix} I & -D_{11} \end{pmatrix}.
   $$
   Moreover, for $u = (u_1, u_2) \in (F^{O_i})^2$, the normalized last projection is $\alpha_2 = (u_1 - u_2 B_{11}) S_B^{-1}$, and $x \in K_i$ iff $w := u_1 - u_2 B_{11}$ satisfies $u_2 C_{11} + w M_{11} \in F^{O_i}$ and $w (G_{11} - M_{11} D_{11}) \in F^{A_2(i)}$.

2. **Weakened (H2) Strictly Bypasses Cut (7), Yet Still Fails on Diagonal-$B_{11}$ and Self-Paired $B = D = I$:**
   - On `internal` ($n = 8$) and `C4xTT3` ($n = 12$), Astra 164's Cut (7) fails (full row injectivity is impossible), yet `B = D = I` achieves $c_\Phi = c_\Psi = 0$, $\gamma_i = 0\ \forall i$, and (H2) on all positive-excess rows. On $C_4(1, 1, 2, 1)$ and $C_4(2, 2, 3, 2)$, `B = D = I` achieves (H1)+(H2)+(H3) with $c_\Phi + c_\Psi = n - 1 < n$ while failing full row injectivity.
   - **Generalized Diagonal-$B_{11}$ Obstruction ($q = 3$):** For **any** $(P_0, E) \in \mathcal{V}^\times(D)$ with $B_{11} \in B_0$ diagonal (even with $B_{12} = I$ and arbitrary $B_{21}, B_{22}, D, G$!), $c_{\Phi, i}(E) \ge d_3(i) - d_1(i) + r_{\mathrm{proj}}(i)$ at every vertex $i \in V$.
   - **All-$q \ge 3$ Self-Paired $B = D = I$ Obstruction on Diameter-$\le q$ Digraphs:** On any $Q\mathrm{Free}(q)$ digraph of diameter $\le q$ (or its twin blowup), every $w \in O_i$ satisfies $(w, i) \notin A_{q-1}$ by $Q\mathrm{Free}(q)$ and $(w, i) \in A_q$ by diameter $\le q$, giving $O_i \subseteq L_q^-(i)$ and symmetrically $I_i \subseteq L_q(i)$, hence
     $$
     d_q^-(i) \ge d_1(i) \qquad \text{and} \qquad d_q(i) \ge d_1^-(i) \qquad \forall i \in V.
     $$
     At $B = D = I$ ($M_{aj} \in B_{\min(a, j)}$), column block $r$ of $M_i^{\mathrm{row}}$ is hit only by $M_{rr}|_{O_i \to L_q(i)}$ and row block $r$ of $M_i^{\mathrm{col}}$ only by $M_{rr}|_{L_q^-(i) \to I_i}$. Hence at every vertex $i$: either $d_1^-(i) < d_1(i)$ (forcing $c_{\Psi, i}(I) \ge d_q^-(i) - d_1^-(i) \ge d_1(i) - d_1^-(i) \ge 1$ unconditionally), or $d_1^-(i) \ge d_1(i)$ (forcing $d_q(i) \ge d_1(i)$ and $c_{\Phi, i}(M) \ge d_q(i) - d_1(i) + r_{\mathrm{proj}}(i)$, so generic $M$ has $r_{\mathrm{proj}}(i) = 0$!). In particular, since $\sum_i d_1(i) = \sum_i d_1^-(i)$, some vertex always has $d_1^-(i) \ge d_1(i)$ and kills (H2) generically on `B = D = I`.

**Proof.**
*(1)* From $BM = C$ row-block 1 ($B_{12} = I$): $M_{21} = C_{11} - B_{11} M_{11}$ and $M_{22} = C_{12} - B_{11} M_{12}$. Substituting into $MD = G$ column-block 1 ($D_{21} = I$) gives $M_{12} = G_{11} - M_{11} D_{11}$ and $(C_{11} - B_{11} M_{11}) D_{11} + C_{12} - B_{11}(G_{11} - M_{11} D_{11}) = G_{21}$, in which $B_{11} M_{11} D_{11}$ cancels identically, yielding $C_{11} D_{11} + C_{12} = B_{11} G_{11} + G_{21}$ and the stated factorization of $M$. Row-block 2 of $BM = C$ and column-block 2 of $MD = G$ become $C_{21} = B_{22} C_{11} + S_B M_{11}$, $C_{22} = B_{22} C_{12} + S_B(G_{11} - M_{11} D_{11})$, $G_{12} = G_{11} D_{22} + M_{11} S_D$, $G_{22} = G_{21} D_{22} + (C_{11} - B_{11} M_{11}) S_D$. Because $B_1 B_1 \subseteq B_2$, the terms $B_{22} C_{11}, B_{22} C_{12}, G_{11} D_{22}, G_{21} D_{22}$ lie automatically in $B_2$, leaving exactly the four stated linear conditions. Writing $(u_1, u_2) = (\alpha_1, \alpha_2) B$ gives $\alpha_1 = u_2 - \alpha_2 B_{22}$ and $u_1 - u_2 B_{11} = \alpha_2 S_B$; multiplying $(u_1, u_2)$ into the factorization of $M$ yields $(uM)_1 = u_2 C_{11} + w M_{11}$ and $(uM)_2 = u_2 C_{12} + w(G_{11} - M_{11} D_{11})$, where $u_2 C_{12} \in A_1 B_1 \subseteq A_2(i)$ never escapes $A_2(i)$.

*(2)* When $B_{11} \in B_0$ is diagonal (at $q = 3$), for any $u = (u_1, u_2) \in (F^{O_i})^2$, the vector $w$ (defined as $u_1 - u_2 B_{11}$ on the $B_{12}(i,i) \neq 0$ coordinates and $u_2$ on the $B_{12}(i,i) = 0$ coordinates) still lies inside the $d_1(i)$-dimensional space $F^{O_i}$ and maps into the forbidden coordinates $\overline{A_2(i)} \supseteq L_3(i)$ via a linear map $T_i : F^{O_i} \to F^{\overline{A_2(i)}}$ while the complementary $u$-combination maps automatically into $A_2(i)$. Hence $r_{\mathrm{proj}}(i) \le \dim \ker T_i = d_1(i) - \operatorname{rank} T_i$, while the second column block of $M_i^{\mathrm{row}}$ has rank $\operatorname{rank} T_i$, so $\operatorname{rank}(M_i^{\mathrm{row}}) \le d_2(i) + \operatorname{rank} T_i$ and $c_{\Phi, i}(E) = d_2(i) + d_3(i) - \operatorname{rank}(M_i^{\mathrm{row}}) \ge d_3(i) - \operatorname{rank} T_i \ge d_3(i) - d_1(i) + r_{\mathrm{proj}}(i)$. The $B = D = I$ argument for general $q \ge 3$ is identical on block $r$, using $O_i \subseteq L_q^-(i)$ and $I_i \subseteq L_q(i)$. $\square$

### 3.2 Tangent Spaces, Local Deformations, and All-$q \ge 3$ Universal Reducibility of $\mathcal{V}^\times(D)$

At Two-Copy (8), $M_{11} = G_{11} = D_{11} = 0$ forces $\operatorname{rank}(M) \le n$ and huge defect $c_\Phi, c_\Psi$, whereas at $B = D = I$, $\operatorname{rank}(M) = 2n$. Computing exact Zariski tangent dimensions at $q = 3$ ([verify_neon165.py](verify_neon165.py)) already separates the two loci:
- $C_4$ ($144$ vars): $\dim T_{B=D=I}\mathcal{V} = 84$ vs $\dim T_{\mathrm{TC}(8)}\mathcal{V} = 92$;
- $C_4(1, 1, 2, 1)$ ($200$ vars): $116$ vs $126$;
- $D_3 = C_4(2, 1, 2, 1)$ ($268$ vars): $154$ vs $164$;
- `internal` ($462$ vars): $250$ vs $282$.

On $D_3 = C_4(2, 1, 2, 1)$ (fibers $F_0 = \{0, 1\}, F_1 = \{2\}, F_2 = \{3, 4\}, F_3 = \{5\}$), the Two-Copy locus **can** be smoothly deformed inside $\mathcal{V}^\times(D_3)$ (by solving Theorem 4(1) with $D_{11}(5, F_0) = D_{11}(2, F_2) = 0$ and $S_D(5, 2) = S_D(2, 5) = 0$ so that the rank-$1$ cross equations $B_{11}(F_2, 5) G_{11}(5, F_0) = C_{11}(F_2, 5) D_{11}(5, F_0)$ and $B_{11}(F_2, 5) G_{12}(5, 2) = C_{11}(F_2, 5) D_{12}(5, 2)$ decouple) to drop $c_\Phi$ from $12$ all the way to its exact minimum $4$ ($c_{\Phi, 2} = c_{\Phi, 5} = 0$) while preserving full row injectivity! **Yet $c_{\Psi, 2} = c_{\Psi, 5} = 1$ remains rigidly forced** ($c_\Psi = 6$ vs minimum $4$). Theorem 5 proves that this is not an artifact of our deformation, but a **universal topological splitting of $\mathcal{V}^\times(D)$ into disjoint irreducible components for every $q \ge 3$ and every field $F$**.

#### Theorem 5 (All-$q \ge 3$, Arbitrary-Field Universal Reducibility & Component Splitting of $\mathcal{V}^\times(D)$)
For every $q \ge 3$, let $D_q := C_{q+1}(2, 1, 2, 1, \dots, 1)$ ($n = q + 3$ vertices, fibers $F_0 = \{0, 1\}$, $F_1 = \{2\}$, $F_2 = \{3, 4\}$, $F_3 = \{5\}, \dots, F_q = \{q + 2\}$), and let $v_1 := 2 \in F_1$. Then:
1. **Complete Local Minimality Profile at $v_1$:** $D_q$ is strongly connected, $Q\mathrm{Free}(q)$, satisfies $J_{v_1} = \{v_1\}$, $\delta(v_1) = \delta^-(v_1) = q - 2 \ge 1$, both forward and reverse arc-minimal proper-subset Hall bounds ($q |S| \le |B_{q-1}[S]|$ for all $S \subsetneq O_{v_1}$ and $q |S| \le |B_{q-1}^-[S]|$ for all $S \subsetneq I_{v_1}$), and the global Two-Copy matching condition (Astra 164 §5.2) at every vertex.
2. **All-$q$ Component Splitting over Every Field $F$:** Inside the Zariski-open subvariety
   $$
   \mathcal{W}_q := \bigl\{(P_0, E) \in \mathcal{V}^\times_{\mathrm{diag}}(D_q) : c_{\Phi, v_1}(E) = 0\bigr\},
   $$
   the two subsets
   $$
   \mathcal{U}_1(v_1) := \bigl\{(P_0, E) \in \mathcal{W}_q : c_{\Psi, v_1}(P_0) = 0\bigr\}, \qquad
   \mathcal{U}_2(v_1) := \bigl\{(P_0, E) \in \mathcal{W}_q : r_{\mathrm{proj}}(v_1) \ge 1\bigr\}
   $$
   are **both Zariski-open in $\mathcal{W}_q$**, **both nonempty over every field $F$** (certified by explicit $\{0, 1, -1\}$ witnesses over $\mathbb{Z}$), and **disjoint** ($\mathcal{U}_1(v_1) \cap \mathcal{U}_2(v_1) = \varnothing$). Consequently, $\mathcal{W}_q$ and $\mathcal{V}^\times(D_q)$ are **reducible** ($\ge 2$ irreducible components) for every $q \ge 3$ and every field $F$.
3. **Four-Component Splitting at $q = 3$:** On $D_3 = C_4(2, 1, 2, 1)$, the two positive-excess singleton vertices $v_1 = 2$ and $v_3 = 5$ yield **four** pairwise-disjoint nonempty Zariski-open subsets $\mathcal{U}_{\sigma_2, \sigma_5} := \mathcal{U}_{\sigma_2}(2) \cap \mathcal{U}_{\sigma_5}(5)$ ($\sigma_2, \sigma_5 \in \{1, 2\}$) inside $\{c_{\Phi, 2} = c_{\Phi, 5} = 0\} \cap \mathcal{V}^\times_{\mathrm{diag}}(D_3)$, proving at least **$4$ distinct irreducible components** over every field $F$.

**Proof.**
*(1)* Direct verification: $O_{v_1} = F_2$ ($d_1 = 2$), $I_{v_1} = F_0$ ($d_1^- = 2$), $A_q(v_1) = A_q^-(v_1) = V \setminus \{v_1\}$ (size $q + 2$), so $J_{v_1} = \{v_1\}$ and $\delta(v_1) = \delta^-(v_1) = 2q - (q + 2) = q - 2 \ge 1$. For any singleton $S = \{u\} \subsetneq F_2$, $B_{q-1}[S] = \{u\} \cup F_3 \cup \cdots \cup F_q \cup F_0$ has size $1 + (q - 2) + 2 = q + 1 \ge q |S|$; identically in reverse. At any vertex $i \in F_t$ and $1 \le s \le q - 2$, $|B_s[S] \setminus O_i| \ge s$ while $(s - 1) d_1(i) + |S| \le 2 s$ (since $d_1(i) \le 2$), giving the global Two-Copy matching.

*(2)* First verify Zariski-openness inside $\mathcal{W}_q$: $c_{\Psi, v_1}(P_0) = 0$ is the nonvanishing of at least one $\dim Z_{*, v_1} \times \dim Z_{*, v_1}$ minor of $\Psi_{P_0}|_{X_{*, v_1}}$. Because $\operatorname{rank}(\Phi_{v_1}) = \dim Z_{v_1}$ is **constant** on $\mathcal{W}_q$, $r_{\mathrm{proj}}(v_1) = \operatorname{rank}(\Phi_{v_1}, \operatorname{proj}_{(r, *)}) - \dim Z_{v_1} \ge 1$ is the nonvanishing of at least one $(\dim Z_{v_1} + 1)$-minor of the augmented map $(\Phi_{v_1}, \operatorname{proj}_{(r, *)})$, hence **Zariski-open in $\mathcal{W}_q$**! Disjointness $\mathcal{U}_1(v_1) \cap \mathcal{U}_2(v_1) = \varnothing$ is immediate from Theorem 3(2) ($r_{\mathrm{proj}}(v_1) \le c_{\Psi, v_1}(P_0)$).

Now exhibit explicit $\{0, 1, -1\}$ points over $\mathbb{Z}$ (with unit determinants $\pm 1$, hence valid over **every** field $F$, including $\mathbb{F}_2$ and $\mathbb{Q}$!):
- **Witness 1 $\in \mathcal{U}_1(v_1)$:** Set $B = D = I_N$ and $C = G = M = \operatorname{diag}(M_1, \dots, M_r)$, where for $1 \le a \le r - 1$, $M_a := E_{3, 4+a} + E_{q+3-a, 0} \in B_a$ (notice $\operatorname{dist}(3, 4+a) = a$ and $\operatorname{dist}(q+3-a, 0) = a$), and $M_r := E_{3, 0} + E_{4, 1} \in B_r$ ($\operatorname{dist}(F_2, F_0) = r$). Clearly $BG = CD$, $\det B = \det D = 1$, and all diagonal vertex pivots equal $I_r$. At row $v_1 = 2$, $M_a|_{F_2 \to L_{a+1}(v_1)}$ maps $3 \mapsto 4 + a$ (rank $1 = |F_{a+2}|$) for $a < r$ and $M_r|_{F_2 \to F_0} = I_2$ (rank $2 = |F_0|$), giving $\operatorname{rank}(M_{v_1}^{\mathrm{row}}) = (r - 1) + 2 = q = |A_q(v_1)| - d_1(v_1) \implies c_{\Phi, v_1} = 0$. Symmetrically, at column $v_1 = 2$, $M_a|_{L_{a+1}^-(v_1) \to F_0}$ maps $q + 3 - a \mapsto 0$ (rank $1$) for $a < r$ and $M_r|_{F_2 \to F_0} = I_2$ (rank $2$), giving $c_{\Psi, v_1} = 0$. (And $r_{\mathrm{proj}}(v_1) = 0$.)
- **Witness 2 $\in \mathcal{U}_2(v_1)$:** On channels $1, \dots, r - 2$, set $B_{aa} = D_{aa} = I_n$ and $C_{aa} = G_{aa} = E_{3, 4+a} \in B_a$. On the bottom-right $2 \times 2$ block of channels $\{r - 1, r\}$, set $B_{11} := E_{3, 5} \in B_1$, $C_{11} := E_{4, q+2} \in B_{r-1}$, $M_{11} := E_{3, 0} + E_{4, 1} \in B_r$, and define:
  $$
  B_{\mathrm{sub}} = \begin{pmatrix} B_{11} & I_n \\ I_n & 0 \end{pmatrix},\quad
  C_{\mathrm{sub}} = \begin{pmatrix} C_{11} & 0 \\ M_{11} & -M_{11} \end{pmatrix},\quad
  D_{\mathrm{sub}} = \begin{pmatrix} I_n & I_n \\ I_n & 0 \end{pmatrix},\quad
  G_{\mathrm{sub}} = \begin{pmatrix} 0 & M_{11} \\ C_{11} & C_{11} \end{pmatrix}.
  $$
  Since $5 \notin \{3, 4\}$, we have $B_{11} M_{11} = 0$, so
  $$
  B_{\mathrm{sub}} G_{\mathrm{sub}} \;=\; \begin{pmatrix} C_{11} & B_{11} M_{11} + C_{11} \\ 0 & M_{11} \end{pmatrix} \;=\; \begin{pmatrix} C_{11} & C_{11} \\ 0 & M_{11} \end{pmatrix} \;=\; C_{\mathrm{sub}} D_{\mathrm{sub}}
  $$
  identically over $\mathbb{Z}$! All blocks satisfy the exact distance-channel supports ($B_{r-1, r-1} \in B_1$, $B_{r-1, r}, D_{r, r-1} \in B_0$, $C_{r-1, *}, G_{*, r-1} \in B_{r-1}$, $C_{r, *}, G_{*, r} \in B_r$). We have $\det B = \det D = (-1)^n \neq 0$, and every diagonal vertex block is $\operatorname{diag}(I_{r-2}, \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix})$ of determinant $-1 \neq 0$. Moreover, $M_{\mathrm{sub}} = B_{\mathrm{sub}}^{-1} C_{\mathrm{sub}} = \begin{pmatrix} M_{11} & -M_{11} \\ C_{11} & 0 \end{pmatrix}$. On row $v_1 = 2$ ($O_{v_1} = \{3, 4\}$): channels $1, \dots, r - 2$ contribute rank $r - 2$ onto $F_3, \dots, F_r$; on channels $r - 1, r$, $(u_{r-1}, u_r) M_{\mathrm{sub}} = (u_{r-1} M_{11} + u_r C_{11},\; -u_{r-1} M_{11})$ has slot $r$ mapping $u_{r-1}$ bijectively onto $F_0 = \{0, 1\}$ (rank $2$) and slot $r - 1$ mapping $u_r(4)$ onto $F_q = \{q + 2\}$ (rank $1$). Hence $\operatorname{rank}(M_{v_1}^{\mathrm{row}}) = (r - 2) + 2 + 1 = q \implies c_{\Phi, v_1} = 0$. Finally, the vector $u_r = e_3$ (all other $u_a = 0$, $v = uM = 0$) lies in $K_{v_1}$ and has normalized last projection
  $$
  (0, e_3) B_{\mathrm{sub}}^{-1} \;=\; (0, e_3) \begin{pmatrix} 0 & I_n \\ I_n & -B_{11} \end{pmatrix} \;=\; (e_3,\; -e_3 B_{11}) \;=\; (e_3,\; -e_5),
  $$
  so $(u B^{-1})_{v_1, (r, 5)} = -1 \neq 0$, certifying $r_{\mathrm{proj}}(v_1) = 1 \ge 1$ (and Witness 2 $\in \mathcal{U}_2(v_1)$)!

Since no irreducible topological space admits two nonempty disjoint open subsets, $\mathcal{W}_q$ (and hence $\mathcal{V}^\times(D_q)$) has at least $2$ distinct irreducible components.

*(3)* On $D_3 = C_4(2, 1, 2, 1)$, the blocks governing row/column $2$ (rows $\{3, 4\}$ of $B, C$; columns $\{0, 1\}$ of $D, G$; pivot at vertex $5$) and those governing row/column $5$ (rows $\{0, 1\}$ of $B, C$; columns $\{3, 4\}$ of $D, G$; pivot at vertex $2$) are completely disjoint inside $M_{12}(\mathbb{Z})$. Assigning either Witness 1 (`bit = 0`) or Witness 2 (`bit = 1`) independently to each of the two blocks (`build_D3_four_components` in [verify_neon165.py](verify_neon165.py)) yields four explicit $\{0, 1, -1\}$ points over $\mathbb{Z}$ lying in $\mathcal{U}_{11}, \mathcal{U}_{12}, \mathcal{U}_{21}, \mathcal{U}_{22}$ respectively, pairwise disjoint by Theorem 3(2). $\square$

---

## 4. Closing Both Remaining Loopholes: Multi-Label Updates & Non-Full-Span / Proper Subalgebras

### 4.1 Multi-Label Update Sets $J \subseteq \{1, \dots, r\}$

#### Theorem 6 (Multi-Label Update Immunity)
1. **Uniqueness in `#79`:** In the standard distance-channel system (`#79`), the update-support axiom $[X, X] \subseteq Z_a$ forces $A_q = A_1 A_r \subseteq A_{a+1}$; on every $Q\mathrm{Free}(q)$ digraph with $L_q \neq \varnothing$ (including every diameter-$\le q$ graph with $n \ge q + 1$), this holds **if and only if $a = r$**, so $J = \{r\}$ is forced uniquely.
2. **Immunity under Modified / Replicated Support Tables:** Suppose one modifies or replicates the channel table (e.g. $k$ copies of the $(q-1)$-channel system with $r' = k(q-1)$ and $k$ top labels $J$ having $Z_a = A_q$ for all $a \in J$) so that multiple labels $a \in J$ satisfy `#78`'s update-support hypotheses $[X, X] \subseteq Z_a$, $X_{\mathrm{odd}} \subseteq Z_a$, and $P^a_{\mathrm{odd}} \setminus I \subseteq Z_a$. Then:
   - At every vertex $i$ where $J_i = \{j : (j, i) \notin A_q\}$ satisfies **(T1)–(T2)**, the proof of Theorem 1 applies verbatim with $F_i^{(J)} = \langle p_{a, k} : a \notin J,\ (k, i) \notin Z_a \rangle$ (evaluating odd coordinates at every $t \in J_i$ annihilates $\alpha_{a, t}(x)$ for **all** $a \in \{1, \dots, r'\}$ simultaneously via $\operatorname{diagVertexBlock}(P_0, t)$!), yielding
     $$
     r_{\mathrm{proj}}^{(J)}(i) \;\le\; \dim\bigl(K_i / (K_i \cap F_i^{(J)})\bigr) \;=\; \dim\bigl(K_i / (H_{P_0})_i\bigr) \;=\; \gamma_i^{(J)} \;\le\; c_{\Psi, i}(P_0).
     $$
   - Replicating the witnesses of Theorem 5 block-diagonally across the $k$ copies shows that $\mathcal{U}_1(v_1)$ and $\mathcal{U}_2^{(J)}(v_1)$ remain nonempty and disjoint on $D_q$. Conversely, enlarging any lower output space $Z_a$ ($a < r$) to $A_q$ without replicating $X$ strictly increases $\dim Z_i$ by $|A_q(i)| - |A_{a+1}(i)|$, destroying the shell excess $q d_1(i) - |A_q(i)|$ (making excess strictly negative on a length-$q$ path). $\square$

### 4.2 Proper Subalgebras & Non-Full-Span Subspace Systems in $M_m(F)$

Astra 164 §8 ruled out full-span exact-distance subspaces in the simple matrix algebra $M_m(F)$, leaving open (lines 362 & 422) **proper subalgebras** of $M_m(F)$ (upper-triangular $T_m(F)$, block-upper-triangular $B_{m_1, \dots, m_s}(F)$, acyclic quiver/path algebras $FQ/I$, and semisimple products $\prod_\alpha M_{m_\alpha}(F)$) and **non-full-span** subspace tables $(U_j, V_j, W_j) \subseteq M_m(F)$. Theorem 7 closes all of them.

#### Theorem 7 (Complete Classification & Obstruction for Proper & Non-Full-Span Subalgebras of $M_m(F)$)
Work over any field $F$ (extending to $\overline{F}$ where noted).

1. **Non-Frobenius & Jacobson-Radical Collapse (Triangular, Block-Triangular, & Acyclic Quiver Algebras):**
   - **No block-upper-triangular algebra $B_{m_1, \dots, m_s}(F)$ ($s \ge 2$, $m_\alpha \ge 1$) and no non-semisimple acyclic quiver algebra $A = FQ/I$ is Frobenius:** Every associative bilinear form $\beta(x, y) = \lambda(x y)$ on $A$ is degenerate.
     *Proof:* For $B = B_{m_1, \dots, m_s}(F)$, let $e_1$ be the identity of the first diagonal block ($m_1 \times m_1$). Then $B e_1 = M_{m_1}(F)$ has dimension $m_1^2$, whereas $e_1 B$ has dimension $m_1 \sum_{\alpha=1}^s m_\alpha > m_1^2$. For every $x \in B$ and $y \in e_1 B$, $x y = (x e_1) y$ depends only on $x e_1 \in B e_1$. Hence $y \mapsto (x \mapsto \lambda(x y))$ maps $e_1 B$ into $(B e_1)^*$, forcing a right-radical kernel of dimension at least $m_1 \sum_{\alpha \ge 2} m_\alpha \ge 1$. For any non-semisimple acyclic quiver algebra $A = FQ/I$, pick a source $v_0$ of $Q$ having at least one nonzero outgoing arrow in $A$; then $\dim(A e_{v_0}) = 1 < \dim(e_{v_0} A)$, so the exact same map $e_{v_0} A \to (A e_{v_0})^* \cong F$ has nontrivial kernel. $\square$
   - **Ambient Trace & Determinant Annihilation of the Radical:** If instead $A = B_{m_1, \dots, m_s}(\overline{F})$ (with $U_j, V_j, W_j \subseteq A$ and $P_0, E \in M_n(A)$) is embedded in the ambient Frobenius algebra $(M_m(\overline{F}), \operatorname{tr})$, then its Jacobson radical $J = \operatorname{Rad}(A)$ (the strictly block-upper-triangular matrices) satisfies **both**:
     1. $\det_{mn}(P) = \prod_{\alpha=1}^s \det_{m_\alpha n}(\pi_\alpha(P))$ for all $P \in M_n(A)$ ($J$ is $100\%$ invisible to the determinant), AND
     2. $\operatorname{tr}(J \cdot A) = 0 \implies J \subseteq W_j^\perp$ for all $j = 1, \dots, q$ (every radical component of $u B_0^{-1}$ lies automatically in $R = Z^\perp$ on every vertex pair $(i, k)$, hence contributes **$0$** to $K / H_P$!).
     In particular, for **all** upper-triangular subalgebras $T_m(F)$ and **all** acyclic quiver algebras $FQ/I$, $\det_{mn}(P)$ factors purely into $1$-dimensional characters $\chi_\alpha : A \to \overline{F}$; whenever $\chi_\alpha(U) \neq 0$ and $\chi_\alpha(V) \neq 0$, Astra 164 §8 Step 1 ($U_i V_j, V_i U_j \subseteq W_\ell$ for $\ell \le i+j$) gives $a_\alpha + b_\alpha \le q$ and $\chi_\alpha(W_\ell) = \overline{F}$ for $1 \le \ell \le a_\alpha + b_\alpha$, so `#77` (`RelationTransversals`) produces a vertex $i_\alpha$ with $|A_{a_\alpha + b_\alpha}(i_\alpha)| \ge |A_{a_\alpha}(i_\alpha)| + |A_{b_\alpha}(i_\alpha)|$ where surjectivity of $\Phi_E$ forces $\chi_\alpha(K_{i_\alpha}) = 0$.

2. **Complete Classification & Impossibility for ALL Finite-Dimensional Semisimple Algebras (Full-Span on $A$):**
   Let $A = \prod_{\alpha=1}^s M_{m_\alpha}(\overline{F})$ be any finite-dimensional semisimple algebra over $\overline{F}$, equipped with exact-distance subspaces $U_j, V_j, W_j \subseteq A$ ($1 \le j \le q$, zero outside) spanning $A$ ($\sum_j U_j = \sum_j V_j = A$) and satisfying $[X, X] \subseteq Z$ and $\dim X_i - \dim Z_i = c(q d_1(i) - |A_q(i)|)$ ($c > 0$) on every $Q\mathrm{Free}(q)$ digraph. Then:
   - **Exact Factor-Split Constant-Basis Classification:** There exist integers $s_\alpha, u_\alpha \ge 1$, potentials $p_{\alpha, 1} \le \cdots \le p_{\alpha, m_\alpha}$ with $\Delta_\alpha := p_{\alpha, m_\alpha} - p_{\alpha, 1} < \min(s_\alpha, u_\alpha)$, and a **single constant invertible element** $g_0 = (g_{0, 1}, \dots, g_{0, s}) \in GL(A)$ such that for every $1 \le k \le q$,
     $$
     g_0^{-1} U_k g_0 = \bigoplus_{\alpha=1}^s \operatorname{span}\{E_{ij}^{(\alpha)} : s_\alpha + p_{\alpha, i} - p_{\alpha, j} \ge k\},
     $$
     and identically for $V_k$ (with $u_\alpha$) and $W_k$ (with $s_\alpha + u_\alpha$).
   - **Universal Failure of Every Solution:** Unlike the single-factor case $s = 1$ (Astra 164 §8), telescoping solutions **do exist** for $s \ge 2$ (e.g. $A = \overline{F}^{q-1}$ with $(s_\alpha, u_\alpha, s_\alpha + u_\alpha) = (1, \alpha, \alpha + 1)$ for $1 \le \alpha \le q - 1$, where $\sum_{\alpha=1}^{q-1} (z + z^\alpha - z^{\alpha+1}) = q z - z^q$). Nevertheless, **every** such solution fails:
     - If some factor $\alpha$ has $\Delta_\alpha \ge 1$, then in the constant basis $g_0$, right evaluation $\Phi_E(u, v) = u G - v D$ (for any $E \in M_n(A)$) preserves factor $\alpha$ and every internal matrix row $i \in \{1, \dots, m_\alpha\}$. At the minimum-potential row $i_{\min} = 1$ ($p_{\alpha, 1} = 0$, $p_{\alpha, j} \ge 0$), every column $j$ has $h_j = a_j + b_j + p_{\alpha, j}$, so on $C_{q+1}$ and every tight interval $I(qd + 1, d)$, internal row $1$ of factor $\alpha$ has strict shortage $\dim X^{(\alpha)}_{1, v} - \dim Z^{(\alpha)}_{1, v} = -d \sum_{j=1}^{m_\alpha} p_{\alpha, j} \le -d \Delta_\alpha < 0$, making $\Phi_E$ **unsurjective**.
     - If $\Delta_\alpha = 0$ for all $\alpha$, then factor $\alpha$ decouples completely with excess $m_\alpha^2(|A_{s_\alpha}(v)| + |A_{u_\alpha}(v)| - |A_{s_\alpha + u_\alpha}(v)|)$ ($s_\alpha, u_\alpha \ge 1$, $s_\alpha + u_\alpha \le q$). By `#77` (`RelationTransversals`), every factor $\alpha$ individually has a vertex $v_\alpha$ with $|A_{s_\alpha + u_\alpha}(v_\alpha)| \ge |A_{s_\alpha}(v_\alpha)| + |A_{u_\alpha}(v_\alpha)|$: on any perturbed rational weight lift of a hypothetical weighted $CH(q)$ counterexample (avoiding the proper hyperplanes $w(A_{s_\alpha + u_\alpha}(v)) = w(A_{s_\alpha}(v)) + w(A_{u_\alpha}(v))$), $\Phi_E^{(\alpha)}$ has strict shortage and fails surjectivity; even at equality, $\pi_\alpha(K_{v_\alpha}) = 0$ kills factor $\alpha$ of $\det(P)$ at $v_\alpha$!

   *Proof of Classification:* Form the descending hulls $\widehat{U}_k, \widehat{V}_k, \widehat{W}_k \subseteq A$, choose adapted bases $e_i, f_i, g_i$ of $A$ with radii $a_i, b_i, h_i$ ($1 \le i \le \dim A$), and construct the $\mathcal{O} = K[[t]]$-lattices $\mathcal{A}, \mathcal{B}, \mathcal{C} \subseteq A \otimes_{\overline{F}} K((t))$ as in Astra 164 §8 Steps 1–2. Testing a length-$q$ path gives $\mu(\mathcal{A}) + \mu(\mathcal{B}) \ge \mu(\mathcal{C})$. Define the nondegenerate trace form $\langle Y, Z \rangle_A := \sum_{\alpha=1}^s \operatorname{tr}(Y^{(\alpha)} Z^{(\alpha)})$ on $A$, let $X = \sum z_i e_i = (X^{(1)}, \dots, X^{(s)})$, put $f_\alpha := \det(X^{(\alpha)})$ with maximum weighted degree $D_\alpha$, and define
   $$
   Q_{ij} := -\langle X^{-1} e_i X^{-1}, e_j \rangle_A \;=\; \sum_{\alpha=1}^s \frac{f_\alpha (f_\alpha)_{ij} - (f_\alpha)_i (f_\alpha)_j}{f_\alpha^2}.
   $$
   Every term in $Q_{ij}$ has weighted degree $\le -a_i - a_j$, whereas $\det(Q) = c_0 \det_A(Y \mapsto X^{-1} Y X^{-1}) = c_0 \prod_{\alpha=1}^s f_\alpha^{-2 m_\alpha}$ ($c_0 \neq 0$). Comparing weighted degrees yields $-2 \sum_\alpha m_\alpha D_\alpha \le -2 \sum_i a_i$, i.e. $\sum_\alpha m_\alpha D_\alpha \ge \sum_i a_i$ in every characteristic! Hence for $x = \sum u_i t^{-a_i} e_i$,
   $$
   \mu(\mathcal{C}) \;\ge\; \mu(x \mathcal{B}) \;=\; \sum_{\alpha=1}^s m_\alpha D_\alpha + \mu(\mathcal{B}) \;\ge\; \mu(\mathcal{A}) + \mu(\mathcal{B}) \;\ge\; \mu(\mathcal{C}).
   $$
   Equality holds throughout, forcing original flags to equal their hulls and $x \mathcal{B} = \mathcal{B} x = \mathcal{A} y = y \mathcal{A} = \mathcal{C}$. Setting $\Lambda := x^{-1} \mathcal{A} = \mathcal{B} y^{-1}$ gives $1_A \in \Lambda$, $\Lambda^2 \subseteq \Lambda$, $\mu(\Lambda) = 0$. Letting $L_\alpha := \Lambda^{(\alpha)} \mathcal{O}^{m_\alpha}$, we have $\Lambda \subseteq \prod_{\alpha=1}^s \operatorname{End}_{\mathcal{O}}(L_\alpha)$, which has volume $0$, so **equality holds** and $\Lambda$ splits completely across the simple factors! By Astra 164 §8 Step 3 in each factor $\alpha$, $L_\alpha = g_\alpha P_\alpha \mathcal{O}^{m_\alpha}$ with $g_\alpha = g_{0, \alpha} + t g_{1, \alpha} + \cdots \in GL_{m_\alpha}(\mathcal{O})$ and $P_\alpha = \operatorname{diag}(t^{-p_{\alpha, 1}}, \dots, t^{-p_{\alpha, m_\alpha}})$, and $\mathcal{A}^{(\alpha)} = t^{-s_\alpha} \Lambda^{(\alpha)}$. Now a constant matrix $e \in M_{m_\alpha}(K)$ lies in $U_k^{(\alpha)}$ iff $t^{s_\alpha - k} P_\alpha^{-1} g_\alpha^{-1} e g_\alpha P_\alpha \in M_{m_\alpha}(\mathcal{O})$. Whenever $k > s_\alpha + p_{\alpha, i} - p_{\alpha, j}$, the $(i, j)$ entry $t^{s_\alpha - k + p_{\alpha, i} - p_{\alpha, j}} ((g_{0, \alpha}^{-1} e g_{0, \alpha})_{ij} + O(t)) \in \mathcal{O}$ forces $(g_{0, \alpha}^{-1} e g_{0, \alpha})_{ij} = 0$. Thus $g_{0, \alpha}^{-1} U_k^{(\alpha)} g_{0, \alpha} \subseteq \operatorname{span}\{E_{ij}^{(\alpha)} : s_\alpha + p_{\alpha, i} - p_{\alpha, j} \ge k\}$ for every $k$; since their dimension sums over $k$ both equal $\mu(\mathcal{A}^{(\alpha)})$, equality holds for every $k$ (and identically for $V_k, W_k$). $\square$

3. **Complete Exhaustion of Non-Full-Span Matrix-Unit Tables in $M_2(F)$ at $q = 3$:**
   Exhausting all $(a, b, h) \in \{0, 1, 2, 3\}^4 \times \{0, 1, 2, 3\}^4 \times \{0, 1, 2, 3\}^4$ (with $U \neq 0$, $[X, X] \subseteq Z$, and exact telescoping excess $c(3 d_1 - |A_3|)$ for some $c > 0$; [verify_neon165.py](verify_neon165.py)) yields:
   - **$518$** telescoping tables in total;
   - Only **$104$** admit surjective $\Phi_E$ on $C_4$ (with maximally supported $E$ satisfying $[X, E] \subseteq Z$);
   - **$48$** of those $104$ have internal row excesses $((0, 0, 0), (2, -1, -1))$ (or swapped), and **all $48$ satisfy $\operatorname{tr}(U_1 \cdot W_3) = 0$** (the odd arcs are $100\%$ trace-invisible to $W_3^\perp$!);
   - The remaining **$56$** (including all $18$ with both $\operatorname{tr}(U_1 \cdot W_3) \neq 0$ and invertible $D_0$) **all** have internal row excesses $((1, -1, 0), (1, 0, -1))$ (or swapped), i.e. row 1 has excess $d_1 - d_2$ and row 2 has excess $d_1 - d_3$, so **every single one fails surjectivity of $\Phi_E$** on any graph with some $d_2 > d_1$ or $d_3 > d_1$ (including $C_4(1, 1, 2, 1)$ and every perturbed weight lift of a hypothetical $CH(3)$ counterexample) and annihilates each internal row at its own `#77` vertex!

---

## 5. Strategic Verdict & Exact Replay

### Blunt Strategic Verdict
**Close the book on the Multichannel Trace-Symplectic Distance-Channel program (`#78`–`#79`, Eq. (21), and its coefficient-algebra generalizations) as a mechanism for proving $CH(3)$ or $CH(q)$.**

The barrier proved in Neon 165 is structural and definitive:
1. **Collapse of the Update Engine:** On every vertex-minimal counterexample to $CH(q)$ (diameter $\le q$) and every twin blowup thereof, Theorem 1 reduces $\gamma_i = \dim(K_i / (H_{P_0})_i)$ to the base point $P_0$ itself (rendering `#78`'s update-perturbation machinery inert and refuting Eq. (21) whenever any positive-excess row exists).
2. **Exact Local Decoupling:** Theorem 3 splits Astra 164's exact sequence (3) vertex-by-vertex into $r_{\mathrm{proj}}^{(J)}(i) \le \gamma_i^{(J)} = \dim(K_i / (H_{P_0})_i) \le c_{\Psi, i}(P_0)$ for every update label set $J$. Thus closing $CH(q)$ via $\mathcal{V}^\times(D)$ is equivalent to forcing the two disjoint conditions $\{c_{\Psi, i_0}(P_0) = 0\}$ and $\{r_{\mathrm{proj}}(i_0) \ge 1\}$ to intersect at some vertex $i_0$ of a hypothetical counterexample.
3. **Component-Splitting Barrier:** Theorem 5 proves on an explicit all-$q \ge 3$ family $D_q = C_{q+1}(2, 1, 2, 1, \dots, 1)$—which satisfies **every** local minimality, bilateral Hall (13), and Cut-(7)/Two-Copy (8) property at $v_1$—that $\mathcal{V}^\times(D_q)$ is **genuinely reducible** over every field $F$, shattering into separate irreducible components: a $\Psi$-surjective component ($\mathcal{U}_1$) where $r_{\mathrm{proj}}(v_1) \equiv 0$, and an (H2)/row-injective component ($\mathcal{U}_2$) where $c_{\Psi, v_1} \ge 1$ identically. Hence **no** Zariski-open intersection, Rado/Hall matching, generic minor, or local deformation inside $\mathcal{V}^\times(D)$ can ever bridge the two components! Any surviving proof inside $\mathcal{V}^\times(D)$ would have to prove that global $\delta_i > 0$ at *all* $n$ vertices forces the two disjoint irreducible components of $\mathcal{V}^\times(D)$ to collide—a global rigidity statement strictly harder than $CH(q)$ itself.
4. **No Algebraic Escape Hatch:** Theorems 6 and 7 seal both remaining loopholes: multi-label update sets $J$ leave the barrier completely intact, and every proper/non-full-span subalgebra of $M_m(F)$ (triangular, block-triangular, acyclic quiver, full-span semisimple, and all $4^{12}$ $M_2(F)$ matrix-unit tables) fails via non-Frobenius/radical annihilation or per-factor/internal-row `#77` obstructions.
5. **Exact Missing Ingredient:** Trace-symplectic bilinearity over a field $F$ sees only **Boolean distance-ball supports** and **local linear-rank accounting**, which decouples vertex-by-vertex (Theorem 3) and cannot distinguish a real local strict vertex ($v_1 \in D_q$) from a global $CH(q)$ counterexample. Future assaults on $CH(3)$ / $CH(q)$ must abandon linear Boolean-support trace duality and exploit **global positivity / nonnegative-cone structure** (such as $(I + q A - J)^{-1} \ge 0$ in `#21`), **real order / semidefinite inequalities**, or **walk multiplicities** $(A^2)_{ij}$ that genuinely couple distinct vertices globally.

### Exact Replay
Run from the `DATG` repository root (`C:\Users\briel\code\datg`):

```sh
python -u -B -W error tools/audit_zero_float.py studies/targets/ch/neon165_symplectic_eq21_coupled_variety/verify_neon165.py
```

Verified result:
- `[AST PASS]`: `15577` AST nodes, `0` floats, `0` raw `/`, stdlib-only.
- `[RUN PASS]`: exit code `0`, `0` warnings, `0` `__pycache__`.
- Exact checks cover all $16$ benchmark digraphs, `C_5` diameter-$>q$ sharpness, `internal` (T1)-sharpness, $N = 1, 2, 3$ twin-blowup $\Omega(N^2)$ scaling, $q = 3$ Schur parametrization and tangent spaces, closed-form $\{0, 1, -1\}$ component-splitting witnesses on $D_q$ ($q = 3, 4, 5, 6$) and $4$-component witnesses on $D_3$ over both $\mathbb{Q}$ and $\mathbb{F}_2$, replicated multi-label $J = \{1, 3\}$, non-Frobenius & radical annihilation on $T_2..T_4, B_{2,1}, B_{2,2}$, semisimple $M_2 \times F$ log-Hessian inequality ($6$ non-coordinate bases $\times 243$ weight vectors), $F^{q-1}$ `#77` sinks, and complete exhaustion of all $4^{12}$ $M_2(F)$ matrix-unit tables at $q = 3$.
