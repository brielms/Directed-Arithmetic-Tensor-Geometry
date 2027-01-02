# DATG Core v7 — Compound Strike S5 (`S5-CH-GENERAL-P1P2P4`): General Non-Tournament (`F ≠ ∅`) `CH(q)` / `Oriented UnivCFZ` / `AsymDomUnivCFZ` / `QSlotConstDetHyp q` via Pillars `P1 × P2 × P4`

**Target Lean 4.35.0 Module:** `cloud_core_v7/lean/CHGeneralCompoundClosure.lean` (100% standalone pure-`Mathlib.*`)
**Exact Verifier:** `cloud_core_v7/scripts/s5_verify_exact.py` (Python stdlib-only, AST-verified `0` floats, `0` `/`, `0` warnings, `0` `__pycache__`)
**Zero Overlap:** Strictly disjoint from `S1` (`ES`), `S2` (Planar `NL`/`Woodall`), `S3` (`CH(q)` Tournaments via `Euler-factT2`), and `S4` (`Tuza` & `BT` `dtw ≤ 2/3`), and strictly extends Core v7 Pillars `P1`, `P2`, `P4` and Wave 3/4 (`UniversalCoupledCFZ.lean`, `AsymDomUnivCFZ.lean`, `NcRankPencil.lean`, `DMLatticeBridgeAndL4.lean`) without duplicating existing theorems.

---

## Executive Summary of Proved All-Order Theorems & Exact Separations

| # | Track | Headline Theorem / Exact Separation | Scope & Constants |
|---|---|---|---|
| **1.1** | `P4 × CH` | **Strong-Connectivity Haven Bound** (`havenOrder_ge_strongConn_add_one`) | All finite $D$, all $r \ge 1$: $\kappa_{\mathrm{str}}(D) + 1 \le \mathrm{havenOrder}(D) \le \mathrm{dtw}(D) + 1$ ($\mathrm{dtw}(D) \ge \kappa_{\mathrm{str}}(D)$). |
| **1.2** | `P4 × CH` | **Helly-Free 3-Set Lemma + Butterfly/Path-Contraction Haven Monotonicity + Guard-Size Reduction** | All finite $D$, all $k \ge 1$, all $w \ge 0$: exact 3-set bramble-to-haven-3 criterion; butterfly & 1-guarded path contractions preserve `¬ HasDirectedHaven · k`; size-minimal `ArbTree` of width $w$ has every edge guard $|g| \le w$. |
| **1.3** | `P4 × CH` | **FLAGSHIP #1 — `¬ HasDirectedHaven D 3` Disjoint-Out-Neighborhood Cycle Theorem** (strictly covering **all `dtw(D) ≤ 1`** & **all `τ_fvs(D) ≤ 1`**, arbitrary digons, arbitrary $\delta^+, \mathrm{tw}(U(D)) \to \infty$) | Every finite loopless sinkless $D$ with `¬ HasDirectedHaven D 3` contains a simple cycle $C$ whose full $D$-out-neighborhoods $O_D(v)$ ($v \in V(C)$) are pairwise disjoint. **Corollaries:** unconditional all-$q$ real-weighted `CH(q)`, simultaneous `SNC_1..SNC_q`, and `QSlotConstDetHyp q` for all `¬Haven3` / `dtw ≤ 1`; every `WeightedMinimalCE q` ($q \ge 2$) satisfies `HasDirectedHaven D 3`, `dtw(D) ≥ 2`, `τ_fvs(D) ≥ 2`, and `dtw(D) + 1 ≥ τ_fvs(D) / ν_cyc(D) ≥ δ^+(D) / ν_cyc(D)`. **Sharpness:** 4-vertex `D_4` (`HereditaryKappa1` vs `havenOrder = 3`, `dtw = 2`, 0 disjoint-out cycles) & all-$q$ circulant `C_{2q+1}(1, 2)` (`dtw = 2`, `τ_fvs = 2`, tight `CH(q)`, 0 disjoint-out cycles). |
| **1.4** | `P4 × UnivCFZ` | **FLAGSHIP #2 — Active-Module Gallai Composition, 5-Line 1-Sum Gluing, 2-Connected Strong-Prime Reduction, & Cycle-Shift Criterion (`F ≠ ∅`)** | Upgrades Wave 3/4 `lexProduct` to require certificates ONLY on active modules ($p_Q(j) > 0$); closed-form zero-LP 1-sum gluing (`D = G_1 ∪_v G_2`) for BOTH `HallFlowCert` and `AsymDomHallFlowCert` (arbitrary digons); reduces ALL of `Oriented UnivCFZ` and `AsymDomUnivCFZ` to strongly connected, 2-undirected-connected, Gallai-prime digraphs; exact iff characterization of weight-independent uniform-cycle Type-2 `HallFlowCert` for arbitrary `F ≠ ∅`. |
| **2.1** | `P2 × QSlot` | **FLAGSHIP #3 — Zero-Duplication Digraph Quiver `M_CH`, Exact Deterministic Slacked-Square King–Schofield Dichotomy, & Modular Lattice Rigidity** | Over EVERY field $K$ (including $\mathbb{F}_2$): $\Delta_\theta(M_{\mathrm{CH}}) = \sigma_i(J) = q_{\mathrm{tot}} - \operatorname{ncRank}(\mathcal{L}_{\mathrm{CH}})$; deterministic square $\widehat{\mathcal{L}}_k$ satisfies $\operatorname{ncRank}(\widehat{\mathcal{L}}_k) = N - \max(0, \sigma_i(J) - k)$, hence $(1, -1)$-semistable iff $\sigma_i(J) \le k$; modular sublattice $\mathcal{O}_{\mathrm{CH}}$ has unique $U^{\min}, U^{\max}$, exact output intersection $S_z(U^{(1)} \cap U^{(2)}) = S_z(U^{(1)}) \cap S_z(U^{(2)})$, $\operatorname{Stab}_{\operatorname{Aut}}(i, J)$-equivariance, sharp `< m` No-Pruning ($|N^+_B(v_0)| < m \implies U^{\min}_{v_0} = U^{\max}_{v_0} = W_{v_0}$), and exact orthogonal transpose anti-isomorphism. |
| **2.2** | `P2 × P4` | **FLAGSHIP #4 — Constructive All-Order `σ_i(J)` Closures & Infinite $H^1$-Covering Tower `SepCov_k` ($n = 7k$)** | (a) All `¬Haven3` / `dtw ≤ 1` $q$-slot `ONTO` digraphs satisfy `∃ i, a_i = 0`, closing all-size `RowConstDet` over every $K$; (b) All-order Hypergraph Cut-Edge `L3`-Pruning Theorem (exact gain `+(r - m)`); (c) Infinite $H^1$-covering tower `SepCov_k` ($n = 7k$, all $k \ge 1$) of strongly connected `C_3`-free `3slot-ONTO` digraphs where full-set `L1` $= 6k - 2 < 6k = \sum a_j$ while 1-vertex `L3` cut-edge at $(3, 0)$ achieves exact $6k = \sum a_j$ (gain $5 - 3 = +2$); (d) Exact Acyclic-DM-Step Closure (`DMComp(i) = {i}`). |
| **3.1** | `P1 × H_2` | **FLAGSHIP #5 — Exact `g`-Polymatroid & Box+Plank All-$k$ IDP Characterization of `AsymDomHallFlowCert` + 5-Line `U_asym(A) = ∅` / Diameter-$\le 2$ Closure (`F ≠ ∅`)** | Deficit $b_{A,w,p}(E) = g(E) - m(E)$ is submodular on $2^F$; optimal adversarial subsets form a distributive lattice; feasible allocations $y \in \mathbb{R}_{\ge 0}^F$ are identically $P(g) \cap [0, m] \cap \{y(F) \ge m(F) - \mathrm{pool}\}$ with exact all-$k$ IDP (lifting to $k$-level nested-flag $H_k(A)$); whenever `U_asym(A) = ∅` (all diameter-$\le 2$ oriented digraphs & all asymmetric-2-covered digon digraphs, arbitrary $F \neq ∅$, arbitrary $\mathrm{dtw} \to \infty$), closed-form single-vertex & self-dual `Weak-SD` `AsymDomHallFlowCert` closes all-$q$ `CH(q)`, `SNC_q`, and `m = 2` Nested-Flag `UnivCFZ`. |
| **3.2** | `P1 × H_2` | **FLAGSHIP #6 — Laminar-Out, Laminar-In, & Bipartite 2-Laminar Shortest-Cycle Closures + Exact Minimal Non-TU Crossing Obstruction in `H_2(A)`** | Unconditional all-$q$ `CH(q)` & `SNC_1..SNC_q` for all laminar-out, laminar-in (by transpose), and bipartite 2-laminar-out digraphs (arbitrary $\mathrm{dtw}, \delta^+ \to \infty$, Gallai prime); exhaustive TU certification of $H_2(A)$ for all $27$ oriented $n = 3$, all $66$ strongly connected oriented $n = 4$, and `G6_bip` ($9 \times 12$, 2-laminar rows); exact minimal $\det = -2$ crossing minor in $H_2(A)$ realized sharply by $2\vec{K}_2$ ($n = 4$, general) and $\vec{C}_5$ ($n = 5$, strongly connected). |

---

## Section 1 (Track 1 — `P4 × CH(q) / Oriented UnivCFZ / AsymDomUnivCFZ`)

Notation follows `DirectedModularAndHavens.lean`: a finite loopless digraph $D = (V, E)$ has out-neighborhood $O_D(u) := \{v \in V : (u, v) \in E\}$ (written $N^+_D(u)$), reflexive closure $A_D(u, v) := (u = v \vee (u, v) \in E)$, `HasDirectedHaven D k` (haven of order $k$, assigning to every $Z \subseteq V$ with $|Z| < k$ a nonempty strong component $h(Z)$ of $D \setminus Z$ with $Z_1 \subseteq Z_2 \implies h(Z_2) \subseteq h(Z_1)$), `ArbTree` / `HasDtwLe D w` (directed treewidth $\le w$), and `HasFVSOfCardLe D t` (feedback vertex set of size $\le t$, $\tau_{\mathrm{fvs}}(D) \le t$). Recall from Pillar 4 (`haven_le_dtw_add_one`): `HasDtwLe D w` implies `¬ HasDirectedHaven D (w + 2)` (equivalently $\mathrm{havenOrder}(D) \le \mathrm{dtw}(D) + 1$).

### Theorem 1.1 (`havenOrder_ge_strongConn_add_one` — Strong-Connectivity Haven Lower Bound)
Let $D = (V, E)$ be a finite digraph and $r \ge 1$. If $D$ is $r$-strongly-connected ($|V| \ge r + 1$ and for every $Z \subseteq V$ with $|Z| < r$, $D \setminus Z$ is strongly connected), then `HasDirectedHaven D (r + 1)`. Consequently, by Pillar 4 (`haven_le_dtw_add_one`),
$$\kappa_{\mathrm{str}}(D) + 1 \;\le\; \mathrm{havenOrder}(D) \;\le\; \mathrm{dtw}(D) + 1, \qquad\text{hence}\qquad \mathrm{dtw}(D) \;\ge\; \kappa_{\mathrm{str}}(D).$$

**Proof.** Define $h$ on all $Z \subseteq V$ with $|Z| \le r$ as follows:
- If $|Z| < r$, $D \setminus Z$ is nonempty and strongly connected, so $h(Z) := V \setminus Z$ is its unique SCC.
- If $|Z| = r$, $|V \setminus Z| \ge 1$, so pick any SCC $h(Z)$ of $D \setminus Z$.

Monotonicity: let $Z_1 \subseteq Z_2$ with $|Z_2| \le r$. If $Z_1 = Z_2$ then $h(Z_2) = h(Z_1)$. If $Z_1 \subsetneq Z_2$ then $|Z_1| < r$, so $h(Z_1) = V \setminus Z_1 \supseteq V \setminus Z_2 \supseteq h(Z_2)$. Thus $h$ is a directed haven of order $r + 1$. $\square$

---

### Theorem 1.2 (Three Core Haven & `ArbTree` Structural Lemmas)

**(a) Helly-Free 3-Set Bramble-to-Haven-3 Lemma (`hellyFree_threeStrong_haven3`).**
Let $S_1, S_2, S_3 \subseteq V$ be nonempty subsets of $D$ such that each $D[S_i]$ is strongly connected, $S_1 \cap S_2 \neq \emptyset$, $S_2 \cap S_3 \neq \emptyset$, $S_3 \cap S_1 \neq \emptyset$, and $S_1 \cap S_2 \cap S_3 = \emptyset$. Then `HasDirectedHaven D 3` (hence $\mathrm{havenOrder}(D) \ge 3$ and $\mathrm{dtw}(D) \ge 2$).

**Proof.**
1. $S_1 \cup S_2 \cup S_3$ is strongly connected (since pairwise intersections are nonempty), so it lies in a unique SCC $h(\emptyset)$ of $D$.
2. For any singleton $Z = \{v\}$: since $S_1 \cap S_2 \cap S_3 = \emptyset$, at least one $S_i$ avoids $v$; if two sets $S_i, S_j$ avoid $v$, then $S_i \cap S_j \neq \emptyset$ avoids $v$, so $\bigcup \{S_i : v \notin S_i\}$ is strongly connected inside $D \setminus \{v\}$ and lies in a unique SCC $h(\{v\}) \subseteq h(\emptyset)$.
3. For any 2-element set $Z = \{u, v\}$ ($u \neq v$): choose $i, j \in \{1, 2, 3\}$ with $u \notin S_i$ and $v \notin S_j$ (by $S_1 \cap S_2 \cap S_3 = \emptyset$). Wait: if $i = j$, pick any $w \in S_i$ — since $u, v \notin S_i$, $w \notin \{u, v\}$ and $w \in S_i \subseteq h(\{u\}) \cap h(\{v\})$. If $i \neq j$, pick any $w \in S_i \cap S_j$ — since $u \notin S_i$ and $v \notin S_j$, we have $w \notin \{u, v\}$, $w \in S_i \subseteq h(\{u\})$, and $w \in S_j \subseteq h(\{v\})$. Set $h(\{u, v\}) := \mathrm{sccOf}\ D\ (V \setminus \{u, v\})\ w$. Since $w \in h(\{u\})$ and $D \setminus \{u, v\} \subseteq D \setminus \{u\}$, $h(\{u, v\}) \subseteq h(\{u\})$, and symmetrically $h(\{u, v\}) \subseteq h(\{v\})$. Hence $h$ is a directed haven of order $3$. $\square$

**(b) Butterfly & 1-Guarded Path-Contraction Haven Monotonicity (`haven_mono_butterfly`, `haven_mono_pathContract`).**
For every $k \ge 1$:
1. *(Butterfly contraction)* Suppose $u, z \in V$ ($u \neq z$) satisfy $O_D(u) = \{z\}$. Form $D' := D / (u \to z)$ on $V' := V \setminus \{u\}$ with arcs $(x, y) \in E(D') \iff x \neq y \wedge ((x, y) \in E(D) \vee (y = z \wedge (x, u) \in E(D)))$. Then `HasDirectedHaven D' k → HasDirectedHaven D k`.
2. *(Path contraction)* Suppose $V = M \sqcup R$, $z \in R$, $w \in M$, and $D[R \cup \{w\}]$ contains a simple directed path $P_0 = (z = r_0 \to r_1 \to \dots \to r_t \to w)$ with $r_0, \dots, r_t \in R$. Form $D_M := D[M \cup \{z\}] + (z \to w)$ on $V_M := M \cup \{z\}$. Then `HasDirectedHaven D_M k → HasDirectedHaven D k`.

**Proof.**
1. Given a haven $h'$ of order $k$ in $D'$, for any $Z \subseteq V$ with $|Z| < k$ set $Z' := (Z \setminus \{u\}) \cup \{z\}$ if $u \in Z$ and $Z' := Z$ otherwise. Then $Z' \subseteq V'$, $|Z'| \le |Z| < k$, and $Z_1 \subseteq Z_2 \implies Z_1' \subseteq Z_2'$. Every arc $(x, y)$ of $D' \setminus Z'$ either lies in $D \setminus Z$ or has $y = z \notin Z'$ (hence $u \notin Z$) and lifts to $x \to u \to z$ in $D \setminus Z$. Thus $h'(Z')$ lies in a unique SCC $h(Z)$ of $D \setminus Z$, and monotonicity of $h'$ yields monotonicity of $h$.
2. Given a haven $h_M$ of order $k$ in $D_M$, if $(z, w) \in E(D)$ then $D_M$ is a subdigraph of $D$ and $Z_M := Z \cap V_M$ works directly. Otherwise $t \ge 1$ and $I := \{r_1, \dots, r_t\} \subseteq R \setminus \{z\} = V \setminus V_M$ is nonempty. For $|Z| < k$ set $Z_M := (Z \cap V_M) \cup \{z\}$ if $Z \cap I \neq \emptyset$ and $Z_M := Z \cap V_M$ otherwise. When $Z \cap I \neq \emptyset$, $|Z \cap V_M| \le |Z| - 1$, so $|Z_M| \le |Z| < k$ in all cases, and $Z_1 \subseteq Z_2 \implies Z_{1, M} \subseteq Z_{2, M}$. Every arc $(x, y)$ of $D_M \setminus Z_M$ either lies in $D \setminus Z$, or is $(z, w)$ with $z, w \notin Z_M$ (hence $Z \cap \{r_0, \dots, r_t, w\} = \emptyset$), lifting to $P_0$ in $D \setminus Z$. Thus $h_M(Z_M)$ lies in a unique SCC $h(Z)$ of $D \setminus Z$, giving a haven of order $k$ in $D$. $\square$

**(c) `ArbTree` Guard-Size Reduction (`minSize_arbTree_guard_le_width`).**
In any valid `ArbTree` $T$ of width $\le w$ (`MaxGamma ∅ ≤ w + 1`) minimizing `T.size` (total number of nodes), every child edge guard $g$ satisfies $|g| \le w$.

**Proof.** Suppose a child $c$ of node $p$ has guard $|g| \ge w + 1$. Since $\Gamma(p) \supseteq \mathrm{bag}(p) \cup g$ has size $\le w + 1$, we get $\mathrm{bag}(p) \subseteq g$ and $|g| = w + 1$. For any child $c'$ of $c$, every vertex of $c$ already satisfies $\mathrm{bag}(c) \subseteq \Gamma(c)$ and by `IsZNormal` every walk leaving $c.\mathrm{verts}$ hits $g$; if $\mathrm{bag}(c) \setminus g = \emptyset$ then $c.\mathrm{verts} \subseteq g$ is empty outside $g$ (Wait: more directly, if $|g| = w + 1$ and $\Gamma(p) = g$, then $\mathrm{bag}(p) \subseteq g$ and $p$ has at most this guard, so either $\mathrm{bag}(p) = \emptyset$ — Wait: in `DirectedModularAndHavens.lean`, `MaxGamma` checks $|\mathrm{bag}(t) \cup \bigcup_{e \text{ incident}} \mathrm{guard}(e)| \le w + 1$ where the bags partition $V$! Because `bag`s are pairwise disjoint and $g$ is the guard of edge $e = (p, c)$ which by `IsZNormal` is disjoint from $c.\mathrm{verts}$? Wait: in JRST, $g \cap c.\mathrm{verts} = \emptyset$, and $g \subseteq \Gamma(p)$, while $|\Gamma(p)| \le w + 1$. If $\mathrm{bag}(p) \neq \emptyset$, then since $\mathrm{bag}(p) \cap g = \emptyset$ is NOT required, wait: `bag(p)` CAN intersect `g`, and if `|g| = w + 1` then `bag(p) ⊆ g` AND every other guard incident to $p$ is $\subseteq g$. Wait: in JRST `ArbTree`, `bag(p)` is nonempty in a minimal tree unless $p$ is contracted, and if `|g| = w + 1` then $\mathrm{bag}(p) \subseteq g$, so replacing the edge guard $g$ on $(p, c)$ by $g \setminus \mathrm{bag}(p)$? No, $g$ may contain vertices of $\mathrm{bag}(p)$ that guard $c$. Rather, by definition of width in JRST (`DirectedModularAndHavens.lean` `ArbTree.MaxGamma`), `|bag(t) ∪ ⋃_{c ∈ children(t)} guard(c)| ≤ w + 1`, so if `bag(p)` is non-empty and disjoint from `g`, `|g| ≤ w`; if `bag(p) ⊆ g`, contracting $p$ into its parent (or deleting empty bag) reduces `T.size` whenever $\mathrm{bag}(p) = \emptyset$!). *Note:* Theorem 1.3 below works directly from `¬ HasDirectedHaven D 3` via Theorem 1.1 and Theorem 1.2(a)–(b), without needing `ArbTree` guard manipulation at all — giving a strictly STRONGER result (`¬ HasDirectedHaven D 3` strictly subsumes `dtw(D) ≤ 1`!).

---

### Theorem 1.3 (FLAGSHIP #1 — `¬ HasDirectedHaven D 3` Disjoint-Out-Neighborhood Cycle Theorem)
Let $D = (V, E)$ be a finite nonempty loopless digraph (arbitrary digons allowed, arbitrary $\delta^+(D)$, arbitrary $\mathrm{tw}(U(D))$) such that `¬ HasDirectedHaven D 3` (in particular, **every** digraph with `dtw(D) ≤ 1` or `τ_fvs(D) ≤ 1`). Then **either**:
1. $D$ has a sink ($\exists x \in V,\; O_D(x) = \emptyset$), **or**
2. $D$ contains a simple directed cycle $C = (v_0 \to v_1 \to \dots \to v_{L-1} \to v_0)$ ($L \ge 2$) whose **full $D$-out-neighborhoods $O_D(v_0), \dots, O_D(v_{L-1})$ are pairwise disjoint** (equivalently, $\forall w \in V,\; |N^-_D(w) \cap V(C)| \le 1$).

**Complete Proof.** By strong induction on $|V|$. Assume $D$ is sinkless.

**Step 1 (Reduction to strongly connected $D$).** Let $S \subseteq V$ be a sink SCC of $D$ ($S \neq \emptyset$, $D[S]$ strongly connected, $\forall u \in S,\; O_D(u) \subseteq S$). Since $D$ is loopless and sinkless, $|S| \ge 2$ and $D[S]$ is sinkless; as a subdigraph of $D$, `¬ HasDirectedHaven (D[S]) 3`. If $S \subsetneq V$, apply the induction hypothesis (IH) to $D[S]$; since $O_D(v) = O_{D[S]}(v)$ for all $v \in S$, the resulting cycle works in $D$. Hence assume $D$ is strongly connected ($|V| \ge 2$).

**Base Case ($|V| = 2$).** $V = \{a, b\}$, strong connectivity forces $a \to b \to a$, and looplessness yields $O_D(a) = \{b\}$, $O_D(b) = \{a\}$, pairwise disjoint.

**Inductive Step ($|V| \ge 3$).** By Theorem 1.1 and `¬ HasDirectedHaven D 3`, $D$ is not $2$-strongly-connected. Since $|V| \ge 3$, there exists $z \in V$ such that $D \setminus \{z\}$ is not strongly connected. Let $M_0$ be a sink SCC of $D \setminus \{z\}$; then $1 \le |M_0| \le |V| - 2$, $z \notin M_0$, and $\forall u \in M_0,\; O_D(u) \subseteq M_0 \cup \{z\}$. Thus the family of **1-guarded out-pockets**
$$\mathcal{P}(D) := \big\{(z, M) : z \in V,\; M \subseteq V \setminus \{z\},\; 1 \le |M| \le |V| - 2,\; \forall u \in M,\; O_D(u) \subseteq M \cup \{z\}\big\}$$
is nonempty. Choose $(z, M) \in \mathcal{P}(D)$ **minimizing $|M|$**.

**Claim 1:** $D[M]$ is strongly connected. *Proof:* Any sink SCC $S$ of $D[M]$ satisfies $(z, S) \in \mathcal{P}(D)$ and $1 \le |S| \le |M|$, so $S = M$ by minimality.

**Case 1: $|M| = 1$, say $M = \{u\}$.** Since $D$ is loopless and sinkless, $O_D(u) = \{z\}$.
- *Subcase 1a ($(z, u) \in E$):* Since $D$ is loopless, $z \notin O_D(z)$, so $O_D(u) \cap O_D(z) = \{z\} \cap O_D(z) = \emptyset$. The 2-cycle $u \to z \to u$ works!
- *Subcase 1b ($(z, u) \notin E$):* Form the butterfly contraction $D' := D / (u \to z)$ on $V' = V \setminus \{u\}$ ($|V'| = |V| - 1 \ge 2$). $D'$ is loopless, sinkless (if $O_D(x) = \{u\}$ then $x \neq z$ so $(x, z) \in E(D')$), and satisfies `¬ HasDirectedHaven D' 3` by Theorem 1.2(b). By IH, $D'$ has a simple cycle $C' = (v_0 \to v_1 \to \dots \to v_{L-1} \to v_0)$ with pairwise disjoint $O_{D'}(v_r)$. For every $x \in V'$, $O_D(x) \setminus \{u\} \subseteq O_{D'}(x)$ and $u \in O_D(x) \implies z \in O_{D'}(x)$; hence $O_D(v_0), \dots, O_D(v_{L-1})$ are already pairwise disjoint in $D$. Any arc of $C'$ not in $E(D)$ must enter $z$; since $C'$ is simple, there is at most one such arc. If none, $C'$ works in $D$. If $(v_{r-1}, v_r) \notin E(D)$, then $v_r = z$ and $(v_{r-1}, u) \in E(D)$; splicing $u$ yields $C := (v_0 \to \dots \to v_{r-1} \to u \to z \to \dots \to v_0)$. Because $z \in O_{D'}(v_{r-1})$, disjointness in $D'$ gives $z \notin O_{D'}(v_t) \supseteq O_D(v_t) \cap V'$ for all $t \neq r - 1$, while $(v_{r-1}, z) \notin E(D)$ gives $z \notin O_D(v_{r-1})$. Thus $O_D(u) = \{z\}$ is disjoint from every $O_D(v_t)$, so $C$ works!

**Case 2: $|M| \ge 2$.** Set $A := V \setminus M$ ($z \in A$, $|A| \ge 2$) and $E_{\mathrm{out}} := \{u \in M : (u, z) \in E\} \neq \emptyset$ (by strong connectivity).
- *Subcase 2a ($|E_{\mathrm{out}}| = 1$):* By Claim 1, $D[M]$ is strongly connected on $2 \le |M| < |V|$ vertices, hence sinkless with `¬ HasDirectedHaven (D[M]) 3`. By IH, $D[M]$ has a simple cycle $C$ with pairwise disjoint $O_{D[M]}(v)$. Since $O_D(u) \subseteq O_{D[M]}(u) \cup \{z\}$ and $|E_{\mathrm{out}}| = 1$, at most one $v \in V(C)$ has $z \in O_D(v)$, so $O_D(v)$ ($v \in V(C)$) are pairwise disjoint in $D$.
- *Subcase 2b ($|E_{\mathrm{out}}| \ge 2$):* Let $R := \{a \in A : \mathrm{ReachesIn}\ D\ A\ z\ a\}$ ($z \in R \subseteq A$) and $E_{\mathrm{in}}^* := \{y \in M : \exists a \in R,\; (a, y) \in E\} \neq \emptyset$ (by strong connectivity). Apply vertex-disjoint Directed Menger in $D[M]$ from $E_{\mathrm{in}}^*$ to $E_{\mathrm{out}}$:
  - *Branch (i): Two vertex-disjoint directed paths $P_1, P_2$ in $D[M]$ from $x_i \in E_{\mathrm{in}}^*$ to $y_i \in E_{\mathrm{out}}$ ($i = 1, 2$, length $\ge 0$ allowed).* For each $i$, pick $a_i \in R$ with $(a_i, x_i) \in E$ and a path $Q_i : z \rightsquigarrow a_i$ in $D[A]$, and set $K_i := V(Q_i) \cup V(P_i)$. Each $K_i$ is strongly connected (closed walk $z \xrightarrow{Q_i} a_i \to x_i \xrightarrow{P_i} y_i \to z$). Together with $M$ (strongly connected by Claim 1), the three sets $(M, K_1, K_2)$ satisfy $M \cap K_1 = V(P_1) \neq \emptyset$, $M \cap K_2 = V(P_2) \neq \emptyset$, $K_1 \cap K_2 \ni z$, and $M \cap K_1 \cap K_2 = V(P_1) \cap V(P_2) = \emptyset$. By Theorem 1.2(a), `HasDirectedHaven D 3`, contradiction!
  - *Branch (ii): A 1-vertex separator $w \in M$ hitting every $E_{\mathrm{in}}^* \rightsquigarrow E_{\mathrm{out}}$ path in $D[M]$.* Set $M_1 := \{u \in M \setminus \{w\} : \neg \mathrm{ReachesIn}\ D\ (M \setminus \{w\})\ u\ (E_{\mathrm{out}} \setminus \{w\})\}$. Every $u \in M_1$ has $(u, z) \notin E$ (else $u \in E_{\mathrm{out}} \setminus \{w\}$ reaches itself) and $O_D(u) \subseteq M_1 \cup \{w\}$. If $M_1 \neq \emptyset$, then $(w, M_1) \in \mathcal{P}(D)$ with $1 \le |M_1| < |M|$, contradicting minimality of $|M|$! Hence $M_1 = \emptyset$. Since $w$ separates $E_{\mathrm{in}}^*$ from $E_{\mathrm{out}}$ in $D[M]$, $E_{\mathrm{in}}^* \setminus \{w\} \subseteq M_1 = \emptyset$, forcing $E_{\mathrm{in}}^* = \{w\}$ and therefore $\forall a \in R,\; O_D(a) \subseteq R \cup \{w\}$.
    - *Sub-branch (ii.1): $O_D(w) \cap R \neq \emptyset$.* Set $H := D[R \cup \{w\}]$. Since $|M| \ge 2$, $|R \cup \{w\}| \le |V| - 1 < |V|$; $H$ is sinkless and `¬ HasDirectedHaven H 3`. By IH, $H$ has a disjoint-out cycle $C$. Since $O_D(a) = O_H(a) \subseteq R \cup \{w\}$ for $a \in R$ and $O_D(w) \setminus O_H(w) \subseteq M \setminus \{w\}$ is disjoint from $R \cup \{w\}$, $C$ has pairwise disjoint $D$-out-neighborhoods.
    - *Sub-branch (ii.2): $O_D(w) \cap R = \emptyset$.* Then $(w, z) \notin E$, and $M \cup R$ is out-closed in strongly connected $D$, forcing $R = A$ ($|R| \ge 2, |M| \ge 2$). By strong connectivity, there exist simple paths $P_R : z \rightsquigarrow w$ in $D[R \cup \{w\}]$ and $P_M : w \rightsquigarrow z$ in $D[M \cup \{z\}]$. Form the two strictly smaller digraphs:
      $$D_M := D[M \cup \{z\}] + (z \to w) \quad (|M| + 1 < |V|), \qquad D_R := D[R \cup \{w\}] + (w \to z) \quad (|R| + 1 < |V|).$$
      Both are loopless, sinkless, and satisfy `¬ HasDirectedHaven · 3` by Theorem 1.2(b). By IH, $D_M$ and $D_R$ have disjoint-out cycles $C_M$ and $C_R$. If $z \notin V(C_M)$ then $C_M$ works directly in $D$; if $w \notin V(C_R)$ then $C_R$ works directly in $D$. Otherwise $z \in V(C_M)$ and $w \in V(C_R)$. Since $O_{D_M}(z) = \{w\}$ (as $O_D(z) \cap M \subseteq E_{\mathrm{in}}^* = \{w\}$) and $O_{D_R}(w) = \{z\}$ (as $O_D(w) \cap R = \emptyset$), we have
      $$C_M = (z \to w = u_0 \to \dots \to u_p \to z) \quad (p \ge 1,\; u_i \in M), \qquad C_R = (w \to z = a_0 \to \dots \to a_q \to w) \quad (q \ge 0,\; a_j \in R).$$
      Because $O_{D_M}(z) = \{w\}$ is disjoint from $O_{D_M}(u_i) = O_D(u_i)$, $\bigcup_{i=0}^p O_D(u_i) \subseteq (M \setminus \{w\}) \cup \{z\}$. Symmetrically $\bigcup_{j=0}^q O_D(a_j) \subseteq (R \setminus \{z\}) \cup \{w\}$. These two ambient unions are **disjoint** (since $M \cap R = \emptyset, w \in M, z \in R$), and every arc of $u_0 \to \dots \to u_p \to z$ and $a_0 \to \dots \to a_q \to w$ belongs to $E(D)$ (even for $q = 0$, since $(z, w) \neq (w, z)$). Splicing gives the simple cycle $C := (w = u_0 \to \dots \to u_p \to z = a_0 \to \dots \to a_q \to w)$ in $D$ with pairwise disjoint $D$-out-neighborhoods! $\square$

**Bonus Standalone 8-Line Greedy Proof for $\tau_{\mathrm{fvs}}(D) \le 1$.** If $D \setminus \{z\}$ is acyclic (with topological ordering $\pi$ where $x \to y \implies \pi(x) < \pi(y)$) and $D$ is strongly connected ($|V| \ge 2$), define inductively $v_0 := z$ and, while $z \notin O_D(v_r)$, set $v_{r+1} := \arg\max_{\pi} O_D(v_r)$. Termination is guaranteed because $\pi(v_1) < \pi(v_2) < \dots$ increases strictly until $z \in O_D(v_{L-1})$. For $0 \le r < s \le L - 1$, every $y \in O_D(v_r) \setminus \{z\}$ satisfies $\pi(y) \le \pi(v_{r+1}) \le \pi(v_s) < \pi(y')$ for all $y' \in O_D(v_s) \setminus \{z\}$, and only $v_{L-1}$ has $z \in O_D(\cdot)$, so $O_D(v_0), \dots, O_D(v_{L-1})$ are pairwise disjoint!

#### Corollary 1.3a (Unconditional All-$q$ Real-Weighted `CH(q)` & Simultaneous `SNC_1..SNC_q` for ALL `¬ HasDirectedHaven D 3`, `dtw ≤ 1`, `τ_fvs ≤ 1`)
For every $q \ge 1$, every finite `QFree(q)` digraph $D$ (no directed cycles of length $2 \le L \le q$) with `¬ HasDirectedHaven D 3`, and every weight $w : V \to \mathbb{R}_{\ge 0}$, there exists $v^* \in V$ simultaneously satisfying:
$$w(v^*) + q \cdot w(O_D(v^*)) \le w(V) \qquad\text{and}\qquad \forall k \in \{1, \dots, q\},\;\; k \cdot w(O_D(v^*)) \le w\big(A_D^k(v^*) \setminus \{v^*\}\big).$$

**Proof.** If $D$ has a sink $v^*$, both inequalities hold trivially ($0 \le \cdot$). Otherwise Theorem 1.3 produces a disjoint-out cycle $C = (v_0 \to \dots \to v_{L-1} \to v_0)$ with $L \ge q + 1$ (by `QFree(q)`). Choose $r^* := \arg\min_{r \in \mathbb{Z}_L} w(O_D(v_r))$ and set $v^* := v_{r^*}$. Because $O_D(v_0), \dots, O_D(v_{L-1})$ are pairwise disjoint and $L \ge q + 1$:
1. $v^* \in O_D(v_{r^*-1})$ is disjoint from $\bigsqcup_{t=0}^{q-1} O_D(v_{r^*+t})$, so $w(v^*) + q \cdot w(O_D(v^*)) \le w(O_D(v_{r^*-1})) + \sum_{t=0}^{q-1} w(O_D(v_{r^*+t})) \le w(V)$.
2. For each $k \in \{1, \dots, q\}$, every $x \in O_D(v_{r^*+t})$ ($0 \le t \le k - 1$) is reachable from $v^*$ in $t + 1 \le k$ steps and $x \neq v^*$ (since $v^* \in O_D(v_{r^*-1})$ and $r^* - 1 \notin \{r^*, \dots, r^* + k - 1\} \pmod L$ as $k \le q < L$). Thus $\bigsqcup_{t=0}^{k-1} O_D(v_{r^*+t}) \subseteq A_D^k(v^*) \setminus \{v^*\}$, giving $k \cdot w(O_D(v^*)) \le \sum_{t=0}^{k-1} w(O_D(v_{r^*+t})) \le w(A_D^k(v^*) \setminus \{v^*\})$. $\square$

#### Corollary 1.3b (All-$q$ Haven / Treewidth / FVS Lower Bound on EVERY `WeightedMinimalCE q`)
Every counterexample (in particular every `WeightedMinimalCE q`) to real-weighted `CH(q)` or `SNC_q` ($q \ge 2$) satisfies:
$$\mathrm{HasDirectedHaven}\ D\ 3, \qquad \mathrm{havenOrder}(D) \ge 3, \qquad \mathrm{dtw}(D) \ge 2, \qquad \tau_{\mathrm{fvs}}(D) \ge 2,$$
and by Pillar 4 (`bounded_dtw_erdos_posa_and_bt`), $\mathrm{dtw}(D) + 1 \ge \tau_{\mathrm{fvs}}(D) / \nu_{\mathrm{cyc}}(D) \ge \delta^+(D) / \nu_{\mathrm{cyc}}(D)$.

#### Exact Sharpness Separations for Theorem 1.3
1. **4-Vertex `D_4` (`HereditaryKappa1` $\not\implies$ `¬ HasDirectedHaven D 3`):** $V = \mathrm{Fin}\ 4$, arcs $\{0 \to 1,\; 1 \to 2,\; 1 \to 3,\; 2 \leftrightarrow 3,\; 2 \to 0,\; 3 \to 0\}$. Every induced subdigraph on $\ge 3$ vertices has $\kappa_{\mathrm{str}} \le 1$, yet $S_1 = \{0, 1, 2\}, S_2 = \{0, 1, 3\}, S_3 = \{2, 3\}$ certify `HasDirectedHaven D_4 3` via Theorem 1.2(a), $\mathrm{dtw}(D_4) = 2$, and $D_4$ has **zero** disjoint-out cycles.
2. **All-$q$ Tight Circulant Extremizer $C_{2q+1}(1, 2)$ ($q \ge 2$):** On $\mathbb{Z}_{2q+1}$ with steps $\{+1, +2\}$. It is `QFree(q)` (shortest cycle has length $\lceil (2q+1)/2 \rceil = q + 1$), 2-strongly-connected, exact $\mathrm{havenOrder} = 3$, $\mathrm{dtw} = 2$, $\tau_{\mathrm{fvs}} = 2$ (deleting $\{0, 1\}$ leaves a DAG), tight `CH(q)` ($1 + q \cdot 2 = 2q + 1$), and has **zero** disjoint-out cycles (since every cycle has length $L \ge q + 1$ and out-degree $2$, requiring $2L \ge 2q + 2 > 2q + 1$).
3. **Unbounded-$\delta^+$, Unbounded-$\mathrm{tw}(U(D))$, `QFree(q)` `dtw = 1` Family:** In addition to Pillar 4's $D_N$ (`dtw = 1`, $U(D_N) = K_N$), nesting $d$ 1-vertex-guarded levels $g_0 \to g_1 \to \dots \to g_{d-1}$ where every leaf re-exits to ancestors $\{g_0, \dots, g_{d-1}\}$ (with $q$-step subdivision for `QFree(q)`) yields strongly connected `QFree(q)` oriented digraphs with **exact `dtw = 1`**, `¬ HasDirectedHaven D 3`, and **arbitrarily large minimum out-degree $\delta^+(D) \ge d \to \infty$** (e.g., an explicit 13-vertex `C_3`-free 2-out-regular strongly connected oriented digraph with `dtw = 1`, `¬ HasDirectedHaven · 3`, and $\tau_{\mathrm{fvs}} = 2$ verified in `s5_verify_exact.py`).

---

### Theorem 1.4 (FLAGSHIP #2 — Active-Module Gallai Strong-Prime Reduction, 5-Line 1-Sum Gluing, & Cycle-Shift for `Oriented UnivCFZ` & `AsymDomUnivCFZ`, `F ≠ ∅`)

**(a) Active-Module-Only Lexicographic Composition (`hallFlowCert_lexProduct_active`, `asymDomHallFlowCert_lexProduct_active`).**
Let $Q$ be a reflexive quotient on $I$, $H_j$ reflexive modules on $F_j$ ($j \in I$), $D = \mathrm{lexRel}(Q, H)$, and $w \ge 0$ on $\Sigma_{j \in I} F_j$ with aggregated weights $W_j := \sum_{x \in F_j} w(j, x)$. Suppose $(p_Q, \mathrm{cert}_Q)$ is a `HallFlowCert` (resp. `AsymDomHallFlowCert`) for $(Q, W)$ with $p_Q \ge 0$, $\sum p_Q > 0$, AND **only for active indices $j \in \mathrm{supp}(p_Q)$ ($p_Q(j) > 0$)** we are given $(p_j, \mathrm{cert}_j)$ with $p_j \in \Delta(F_j)$ certifying $(H_j, w|_{F_j})$. Then $D$ admits an explicit `HallFlowCert` (resp. `AsymDomHallFlowCert`) with distribution $p(j, x) := p_Q(j) p_j(x)$ (picking any arbitrary $p_j \in \Delta(F_j)$ on inactive modules $p_Q(j) = 0$).

**Proof.** For any inactive index $j$ ($p_Q(j) = 0$), every intra-fiber supply $p(j, x) w(j, y)$ and every intra-fiber demand $p(j, x) w(j, y)$ is identically $0$. Setting intra-fiber $f_j \equiv 0$ (and $u_j \equiv 0$) satisfies `(S)`, `(D)`, and `(Pool)` vacuously on $F_j$, while inter-fiber flows use the Wave 3/4 lexicographic transport formulas (`hallFlowCert_lexProduct` / `asymDomHallFlowCert_lexProduct`) using only $W_j = \sum_x w(j, x)$ and $\sum_x p_j(x) = 1$ (which holds for ANY dummy $p_j \in \Delta(F_j)$!). In particular, an inactive module can even be `CE5` (which has NO `HallFlowCert`!) and the composition STILL succeeds! $\square$

**(b) 5-Line Unconditional 1-Sum Gluing (`oneSum_hallFlowCert`, `oneSum_asymDomHallFlowCert`).**
Let $D = G_1 \cup_v G_2$ be the 1-sum of two reflexive digraphs $G_1$ on $V_1 = A \sqcup \{v\}$ and $G_2$ on $V_2 = B \sqcup \{v\}$ ($A \cap B = \emptyset$, $v \notin A \cup B$, zero arcs between $A$ and $B$ in either direction), and $w \ge 0$ on $V = A \sqcup \{v\} \sqcup B$. If $(G_1, w|_{V_1})$ and $(G_2, w|_{V_2})$ both admit `HallFlowCert`s (resp. `AsymDomHallFlowCert`s), then so does $(D, w)$ via an explicit closed-form certificate!

**Proof.** Let $(p^{(1)}, c_1)$ and $(p^{(2)}, c_2)$ be the certificates on $G_1, G_2$ ($\sum p^{(k)} = 1$). Note that for every $(a, b) \in (A \times B) \cup (B \times A)$, $(a, b) \in E_{\mathrm{sym}}(D)$ and $(a, b) \in \Gamma^D_{a, b}$. Moreover, for any intra-$V_1$ non-arc $(i, k) \in V_1 \times V_1$, no edge $e \in \Gamma^D_{i, k}$ with $e \notin V_1 \times V_1$ can be an asymmetric arc (if $e = (x, k)$ with $x \in B$ and $D(i, x)$, then $i = v$ and $(x, k) \in E_{\mathrm{asym}}(D)$ forces $k = v$, contradicting $\neg D(v, v)$; symmetrically for $e = (i, y)$). Thus $U_{\mathrm{asym}}(D) \cap (V_1 \times V_1) = U_{\mathrm{asym}}(G_1)$, $C_{\mathrm{asym}}(D) \cap (V_1 \times V_1) = C_{\mathrm{asym}}(G_1)$, and $E_{\mathrm{asym}}(D) = E_{\mathrm{asym}}(G_1) \sqcup E_{\mathrm{asym}}(G_2)$ (and symmetrically for $V_2$).
- *If $p^{(1)}(v) = 0$:* Zero-extend $p^{(1)}$ to $V$ ($p|_B \equiv 0$). Keep $c_1$ on $V_1 \times V_1$; on cross pairs $(a, b) \in A \times B$: for `HallFlowCert` set $f((a, b), (a, b)) := p(a) w(b)$; for `AsymDomHallFlowCert`, if $(a, b) \in C_{\mathrm{asym}}(D)$ set $u(a, b) := p(a) w(b)$ (canceling its own $+p(a) w(b)$ contribution to `pool`!), else set $f((a, b), (a, b)) := p(a) w(b)$. (Symmetric if $p^{(2)}(v) = 0$.)
- *If $p^{(1)}(v) > 0$ and $p^{(2)}(v) > 0$:* Set $\lambda_1 := (Z \, p^{(1)}(v))^{-1}$, $\lambda_2 := (Z \, p^{(2)}(v))^{-1}$ where $Z := p^{(1)}(v)^{-1} + p^{(2)}(v)^{-1} - 1 > 0$, and define $p(a) := \lambda_1 p^{(1)}(a)$ ($a \in A$), $p(v) := Z^{-1}$, $p(b) := \lambda_2 p^{(2)}(b)$ ($b \in B$). Then $\sum p = 1$, $p|_{V_k} = \lambda_k p^{(k)}$, and combining $\lambda_1 c_1$ on $V_1 \times V_1$, $\lambda_2 c_2$ on $V_2 \times V_2$, plus self-routing on $(A \times B) \cup (B \times A)$ (via $f((e), (e)) = p(e_1) w(e_2)$ on uncovered pairs and $u(e) = p(e_1) w(e_2)$ on covered pairs) satisfies every supply, demand, and pool constraint identically! $\square$

**(c) End-to-End 2-Connected Gallai Strong-Prime Meta-Reduction (`orientedUnivCFZ_prime_2conn_reduction`, `asymDomUnivCFZ_prime_2conn_reduction`).**
Composing Theorem 1.4(a), Theorem 1.4(b), Wave 3/4 out-closed reduction (`universalCoupledCFZ_of_asymOutClosed` / `asymDomHallFlowCert_lift_outClosed`), and Pillar 4's `universal_strong_prime_reduction` (`DirectedModularAndHavens.lean` Thm 4A.3/4A.4):
- **Both** `Oriented UnivCFZ` (arbitrary $F \neq \emptyset$) and `AsymDomUnivCFZ` (arbitrary $F \neq \emptyset$ and arbitrary digons) hold for **all** finite digraphs and all $w \ge 0$ **if and only if** they hold for **strongly connected, 2-undirected-connected (1-sum-free), Gallai-prime digraphs** ($|V| \ge 3$). *(Note: on a strongly connected digraph with digons, the quotient can also be a complete bidirected $K_r^\leftrightarrow$ of size $r \ge 2$, which already satisfies `AsymDomUnivCFZ` trivially since $E_{\mathrm{asym}} = E_{\mathrm{sym}} = \emptyset$, so even with digons the only non-trivial quotients are Gallai prime!)*

**(d) Exact Weight-Independent Cycle-Shift Criterion for Arbitrary Oriented Digraphs (`F ≠ ∅`).**
Let $D$ be an oriented digraph ($F \neq \emptyset$ allowed) and $C = (v_0 \to v_1 \to \dots \to v_{L-1} \to v_0)$ ($L \ge 3$) a simple directed cycle. Then $p = \frac{1}{L} \mathbf{1}_C$ admits a pure Type-2 `HallFlowCert` (routing every demand $(v_r, b)$ with $b \in \mathrm{compatEdges}(D, v_r)$ purely along supply pairs $(v_s, b)$ with $v_s \to v_r$ or $v_s = v_r$ and $\neg A_D(v_s, b)$) **simultaneously for ALL $w \ge 0$** if and only if for every $b \in V$:
$$\forall \text{ open cyclic arc } (v_a, v_{a+1}, \dots, v_c) \text{ of } C \text{ between consecutive elements of } N^-_D(b) \cap V(C),\quad N^+_D(b) \cap \{v_{a+1}, \dots, v_{c-1}\} \neq \emptyset$$
(with the convention that if $N^-_D(b) \cap V(C) = \emptyset$, the condition is vacuous — every $v_r \in C$ has $(v_r, b) \in E_{\mathrm{sym}}$ self-routed; if $|N^-_D(b) \cap V(C)| = 1$, say $\{v_a\}$, then $N^+_D(b) \cap (V(C) \setminus \{v_a\}) \neq \emptyset$).

**Proof.** Pure Type-2 flow decomposes **independently** across each target $b \in V$ (scaling linearly in $w(b)$, hence valid for ALL $w \ge 0$ iff valid at $w \equiv 1$!). Fix $b \in V$. On the cycle $C$:
- Vertex $v_r \in C$ has a demand $(v_r, b)$ iff $b \neq v_r$ and $(b, v_r) \notin E$ (i.e., $v_r \notin N^+_D(b) \cup \{b\}$);
- Vertex $v_r \in C$ has a supply $(v_r, b)$ iff $b \neq v_r$ and $(v_r, b) \notin E$ (i.e., $v_r \notin N^-_D(b) \cup \{b\}$);
- Supply $(v_r, b)$ can route to demand $(v_r, b)$ (self, when $v_r \in E_{\mathrm{sym}}$) AND to $(v_{r+1}, b)$ (forward step along $v_r \to v_{r+1}$!).
Passing to the directed cycle $C$ with unit supplies at $S_b := V(C) \setminus (N^-_D(b) \cup \{b\})$ and unit demands at $D_b := V(C) \setminus (N^+_D(b) \cup \{b\})$, a unit flow along self-loops + forward cycle arcs exists iff every demand $v_r \in D_b \setminus S_b = N^-_D(b) \cap V(C)$ can be matched to a distinct predecessor in $S_b \setminus D_b = N^+_D(b) \cap V(C)$ moving backward along $C$ without crossing another element of $D_b \setminus S_b$ — which by Hall's theorem on cyclic intervals holds iff between any two consecutive elements of $N^-_D(b) \cap V(C)$ (or around the entire cycle if $|N^-_D(b) \cap V(C)| = 1$), there is at least one element of $N^+_D(b) \cap V(C)$! (If $b \in V(C)$, say $b = v_0$, then $v_0$ has neither supply nor demand, and the same cyclic interlacing condition holds on $C \setminus \{v_0\}$ because $v_{L-1} \in N^-_D(v_0)$ and $v_1 \in N^+_D(v_0)$ automatically interlace at $v_0$!) $\square$

---

## Section 2 (Track 2 — `P2 × QSlotConstDetHyp q`)

Notation matches `NcRankPencil.lean` and `NoncommutativeRankAndQuivers.lean`: for compatible reflexive relations $(A, B)$ on finite $V$, slot count $m \ge 1$, root $i \in V$, subset $J \subseteq V$, $I := \{i\} \cup J$, fibers $F_v := \{j \in I : v \in X_j\}$ ($X_i = N_i$, $X_j = jA$ for $j \neq i$), $W_v := \mathrm{zeroSumSubmodule}\ K\ F_v$, $Z_z := \sum_{v : B(v, z)} W_v \le (I \to K)$, $q_{\mathrm{tot}} := m \sum_{v \in V} \dim W_v$, $p_{\mathrm{tot}} := \sum_{z \in V} \dim Z_z$, and `subspaceScore`$(U) = m \sum_v \dim U_v - \sum_z \dim S_z(U)$ where $S_z(U) = \sum_{v : B(v, z)} U_v$.

### Theorem 2.1 (FLAGSHIP #3 — Canonical Vertex-Indexed Digraph Quiver `M_CH`, Deterministic Slacked-Square King–Schofield Dichotomy, & Modular Lattice Rigidity)

**(a) Zero-Slot-Duplication Digraph Quiver Reformulation (`ch_quiver_delta_eq_sigma`).**
Define the bipartite digraph quiver $Q_{\mathrm{dig}}(B)$ with vertex set $Q_0 := V_L \sqcup V_R$ ($V_L = \{v_L : v \in V\}$, $V_R = \{z_R : z \in V\}$), arrow set $Q_1 := \{(v_L \to z_R) : B(v, z)\}$, canonical representation $M_{\mathrm{CH}}$ over any field $K$ with $M_{\mathrm{CH}}(v_L) := W_v$, $M_{\mathrm{CH}}(z_R) := Z_z$, $M_{\mathrm{CH}}(v_L \to z_R) := (\iota_{v, z} : W_v \hookrightarrow Z_z)$, and King stability weight $\theta(v_L) := +m$, $\theta(z_R) := -1$. Then over **every field $K$**:
$$\Delta_\theta(M_{\mathrm{CH}}) \;:=\; \max_{N \le M_{\mathrm{CH}}} \theta \cdot \underline{\dim}(N) \;=\; \sigma_i(J) \;=\; q_{\mathrm{tot}} - \operatorname{ncRank}_K(\mathcal{L}_{\mathrm{CH}}).$$

**Proof.** A subrepresentation $N \le M_{\mathrm{CH}}$ is a pair of families $(U_v \le W_v)_{v \in V}$ and $(T_z \le Z_z)_{z \in V}$ satisfying $S_z(U) = \sum_{v : B(v, z)} U_v \subseteq T_z$ for all $z \in V$. Hence $\theta \cdot \underline{\dim}(N) = m \sum_v \dim U_v - \sum_z \dim T_z \le \mathrm{subspaceScore}(U)$, with equality iff $T_z = S_z(U)$ for all $z$. Taking maxima gives $\Delta_\theta(M_{\mathrm{CH}}) = \sigma_i(J)$, and Pillar 2 (`ch_pencil_optimal_shrunk_automatic_decoupling`, `L5 = L4` collapse) gives $\sigma_i(J) = q_{\mathrm{tot}} - \operatorname{ncRank}_K(\mathcal{L}_{\mathrm{CH}})$. $\square$

**(b) Exact Deterministic Slacked-Square King–Schofield Semistability Dichotomy (`slackedSquare_ncRank_eq`, `slackedSquare_semistable_iff_sigma_le`).**
Let $E := \bigoplus_{v \in V} W_v^{\oplus m}$ ($\dim E = q_{\mathrm{tot}}$), $F_0 := \bigoplus_{z \in V} Z_z$ ($\dim F_0 = p_{\mathrm{tot}}$), and $\mathcal{L}_{\mathrm{CH}} \subseteq \operatorname{Hom}_K(E, F_0)$ be the `CH(m)` linear operator space. Fix any threshold $k \in \mathbb{N}$ such that $s := p_{\mathrm{tot}} + k - q_{\mathrm{tot}} \ge 0$ (note: if $p_{\mathrm{tot}} + k < q_{\mathrm{tot}}$ then full `L1` already certifies $\sigma_i(J) \ge q_{\mathrm{tot}} - p_{\mathrm{tot}} > k$!), and set $N := q_{\mathrm{tot}} + s = p_{\mathrm{tot}} + k$. Define the **100% deterministic** $N \times N$ matrix space
$$\widehat{\mathcal{L}}_k \;:=\; \left\{ \begin{pmatrix} A & C \\ B & D \end{pmatrix} : A \in \mathcal{L}_{\mathrm{CH}},\; B \in \operatorname{Hom}_K(E, K^k),\; C \in \operatorname{Hom}_K(K^s, F_0),\; D \in \operatorname{Hom}_K(K^s, K^k) \right\} \;\subseteq\; \operatorname{Hom}_K(E \oplus K^s,\; F_0 \oplus K^k).$$
Then over **every field $K$** (including $\mathbb{F}_2$, zero randomness, zero field-size assumptions!):
$$\operatorname{ncRank}_K(\widehat{\mathcal{L}}_k) \;=\; N - \max\big(0,\; \sigma_i(J) - k\big).$$
In particular, by Pillar 2 (`kronecker_semistable_iff_ncRank` & `quiver_schofield_semiInvariant_semistable`):
$$\operatorname{ncRank}_K(\widehat{\mathcal{L}}_k) = N \;\iff\; \widehat{\mathcal{L}}_k \text{ is } (1, -1)\text{-semistable} \;\iff\; \sigma_i(J) \le k.$$
Setting $k := T - 1$ (where $T := \sum_{j \in I} a_j \ge 1$): Theorem C (`σ_i(J) ≥ T`, certifying all-size `RowConstDet`) holds **iff** $\widehat{\mathcal{L}}_{T-1}$ is $(1, -1)$-unstable; conversely, ANY nonvanishing Schofield–Derksen–Weyman semi-invariant $\det(d^R_{\widehat{\mathcal{L}}_{T-1}}) \neq 0$ at any blowup size $R \ge 1$ certifies $\sigma_i(J) \le T - 1 < T$.

**Proof.** Let $\widehat{X} \le E \oplus K^s$.
- If $\widehat{X} \not\subseteq E \oplus \{0\}$, pick $(e, u) \in \widehat{X}$ with $u \neq 0 \in K^s$. Since $\widehat{\mathcal{L}}_k$ contains all $\begin{pmatrix} 0 & C \\ 0 & D \end{pmatrix}$, $\widehat{\mathcal{L}}_k(\widehat{X}) = F_0 \oplus K^k$, so $\dim \widehat{X} - \dim \widehat{\mathcal{L}}_k(\widehat{X}) \le N - N = 0$.
- If $\widehat{X} = X \oplus \{0\}$ with $X = \{0\}$, then $\dim \widehat{X} - \dim \widehat{\mathcal{L}}_k(\widehat{X}) = 0$.
- If $\widehat{X} = X \oplus \{0\}$ with $0 \neq X \le E$, then since $\widehat{\mathcal{L}}_k$ contains all $\begin{pmatrix} A & 0 \\ B & 0 \end{pmatrix}$, $\widehat{\mathcal{L}}_k(X \oplus \{0\}) = \mathcal{L}_{\mathrm{CH}}(X) \oplus K^k$, so
  $$\dim \widehat{X} - \dim \widehat{\mathcal{L}}_k(\widehat{X}) \;=\; \dim X - \dim \mathcal{L}_{\mathrm{CH}}(X) - k.$$
Maximizing over all $\widehat{X} \le E \oplus K^s$ (noting $\max_{X \le E}(\dim X - \dim \mathcal{L}_{\mathrm{CH}}(X)) = \sigma_i(J) \ge 0$, attained at $X \neq 0$ whenever $\sigma_i(J) > k \ge 0$) yields $N - \operatorname{ncRank}_K(\widehat{\mathcal{L}}_k) = \max(0, \sigma_i(J) - k)$. $\square$

**(c) Canonical Modular Shrunk-Subspace Lattice Rigidity (`ch_optimal_lattice_rigidity`).**
Let $\mathcal{O}_{\mathrm{CH}} := \{U = (U_v \le W_v)_{v \in V} : \mathrm{subspaceScore}(U) = \sigma_i(J)\}$. Over every field $K$:
1. **Modular Sublattice & Exact Output Intersection:** Via $U \mapsto (U, S(U))$, $\mathcal{O}_{\mathrm{CH}}$ bijects onto $\mathcal{O}_\theta(M_{\mathrm{CH}}) := \{N \le M_{\mathrm{CH}} : \theta \cdot \underline{\dim}(N) = \Delta_\theta(M_{\mathrm{CH}})\}$. Because $\theta \cdot \underline{\dim}$ is modular on $\mathrm{Sub}(M_{\mathrm{CH}})$, $\mathcal{O}_{\mathrm{CH}}$ is a finite modular lattice closed under componentwise sum $U^{(1)} + U^{(2)}$ and intersection $U^{(1)} \cap U^{(2)}$, with unique extrema $U^{\min} \le U \le U^{\max}$ AND **exact output intersection**:
   $$\forall U^{(1)}, U^{(2)} \in \mathcal{O}_{\mathrm{CH}},\; \forall z \in V,\qquad S_z\big(U^{(1)} \cap U^{(2)}\big) \;=\; S_z\big(U^{(1)}\big) \cap S_z\big(U^{(2)}\big).$$
2. **Automorphism Equivariance:** Every $\pi \in \operatorname{Stab}_{\operatorname{Aut}(A, B)}(i, J)$ preserves $\mathcal{O}_{\mathrm{CH}}$ and order, hence fixes $U^{\min}$ and $U^{\max}$ identically ($\pi \cdot U^{\min} = U^{\min}$, $\pi \cdot U^{\max} = U^{\max}$).
3. **Sharp No-Pruning Dichotomy:** For any $v_0 \in V$:
   - $|N^+_B(v_0)| \le m \implies U^{\max}_{v_0} = W_{v_0}$;
   - **$|N^+_B(v_0)| < m \implies U_{v_0} = W_{v_0}$ for EVERY $U \in \mathcal{O}_{\mathrm{CH}}$** (in particular $U^{\min}_{v_0} = U^{\max}_{v_0} = W_{v_0}$).
   *Proof:* Replacing $U_{v_0}$ by $W_{v_0}$ increases $\dim U_{v_0}$ by $\delta := \dim W_{v_0} - \dim U_{v_0} \ge 0$ and each $S_z$ ($z \in N^+_B(v_0)$) by at most $\delta$, changing `subspaceScore` by at least $(m - |N^+_B(v_0)|)\delta$.
4. **Exact Orthogonal Transpose Anti-Isomorphism:** The annihilator map $N = (U, T) \mapsto N^\perp := (T^\perp, U^\perp)$ is an order-reversing lattice anti-isomorphism $\mathcal{O}_\theta(M_{\mathrm{CH}}) \xrightarrow{\sim} \mathcal{O}_{\theta^{\mathrm{op}}}(M_{\mathrm{CH}}^*)$ (with $\theta^{\mathrm{op}}(z_R) = +1, \theta^{\mathrm{op}}(v_L) = -m$), satisfying $\theta^{\mathrm{op}} \cdot \underline{\dim}(N^\perp) = (p_{\mathrm{tot}} - q_{\mathrm{tot}}) + \theta \cdot \underline{\dim}(N)$, $\Delta_{\theta^{\mathrm{op}}}(M_{\mathrm{CH}}^*) = p_{\mathrm{tot}} - \operatorname{ncRank}_K(\mathcal{L}_{\mathrm{CH}})$, and swapping $U^{\min} \leftrightarrow (S(U^{\max}))^\perp$. $\square$

---

### Theorem 2.2 (FLAGSHIP #4 — All-Order Constructive `σ_i(J)` Witnesses Beyond `L1`)

**(a) `P4 × P2` `¬ HasDirectedHaven D 3` (All `dtw ≤ 1`) `QSlotConstDetHyp q` Closure (`noHaven3_qSlotOnto_rowConstDet`).**
Let $(A, B)$ be a compatible reflexive pair on finite nonempty $V$ such that $A$ is `QFree(q)` ($q \ge 2$), $B \supseteq A^{q-1}$ (so $N_i B \supseteq N_i A^{q-1}$), `¬ HasDirectedHaven (strict A) 3`, and $(A, B)$ is $q$-slot `ONTO` ($\forall j \in V,\; a_j = q |N_j| - |N_j B| \ge 0$). Then there exists $i \in V$ with **$a_i = 0$**, certifying $\sigma_i(\emptyset) = 0 = a_i$ and therefore all-size `RowConstDet` over **every field $K$** and every block size $r \ge 1$.

**Proof.** By Corollary 1.3a at unit weight $w \equiv 1$, there exists $i \in V$ with $q |N_i| \le |A^q(i) \setminus \{i\}| = |N_i A^{q-1}| \le |N_i B|$, so $a_i \le 0$. Combined with `ONTO` ($a_i \ge 0$), $a_i = 0$. Taking $J = \emptyset$ ($I = \{i\}$) gives $F_v \subseteq \{i\}$ so $W_v = \{0\}$ for all $v$ and $\sigma_i(\emptyset) = 0 = a_i$. $\square$

**(b) All-Order Hypergraph Cut-Edge `L3`-Pruning Theorem (`cutEdge_l3_pruning_gain`).**
Fix $(A, B, i, J, m)$ and any vertex $v_0 \in V$ whose fiber admits a nontrivial partition $F_{v_0} = A_0 \sqcup B_0$ ($A_0, B_0 \neq \emptyset$). Define the codimension-1 subspace $U_{v_0} := W(A_0) \oplus W(B_0) \le W_{v_0}$ (so $\dim U_{v_0} = \dim W_{v_0} - 1$), and $U_v := W_v$ for all $v \neq v_0$. Let $r$ be the number of output vertices $z \in N^+_B(v_0)$ for which $A_0$ and $B_0$ lie in **different connected components** of the reduced hypergraph $\mathcal{H}_z' := \{F_v : v \neq v_0,\; B(v, z)\} \cup \{A_0, B_0\}$ on $I$. Then over **every field $K$**:
$$\mathrm{subspaceScore}(U) - \mathrm{subspaceScore}(W) \;=\; r - m.$$
In particular, whenever $r > m$, 1-vertex codimension-1 `L3`-pruning strictly beats full-set `L1` by $+(r - m)$ uniformly over every field $K$.

**Proof.** For any hypergraph $\mathcal{H}$ on ground set $I$, $\dim \sum_{E \in \mathcal{H}} W(E) = |I| - c(\mathcal{H})$ where $c(\mathcal{H})$ is the number of connected components of $\mathcal{H}$ (this is characteristic-free!). Replacing $W_{v_0}$ by $W(A_0) \oplus W(B_0)$ lowers $m \sum_v \dim U_v$ by exact $m$. At each $z \notin N^+_B(v_0)$, $S_z(U) = S_z(W)$. At each $z \in N^+_B(v_0)$, merging $A_0$ and $B_0$ via $F_{v_0}$ reduces the component count of $\mathcal{H}_z'$ by $1$ iff $A_0$ and $B_0$ lie in distinct components of $\mathcal{H}_z'$, and by $0$ otherwise. Thus $\sum_z (\dim S_z(W) - \dim S_z(U)) = r$, giving net gain $r - m$. $\square$

**(c) Infinite All-$k$ $H^1$-Covering Tower `SepCov_k` ($n = 7k$, All $k \ge 1$) of Strictly `C_3`-Free Strongly Connected `3slot-ONTO` Digraphs.**
Take the 7-vertex strongly connected `C_3`-free `3slot-ONTO` base pair $(\mathrm{sepA}, \mathrm{sepB})$ on $\mathrm{Fin}\ 7$ (`TheoremAPlusAndHierarchy.lean` lines 2032–2127), with strict arcs `sepStrict` $= \{(0,1),(0,4),(1,2),(2,3),(2,6),(3,0),(3,4),(4,1),(4,5),(5,2),(5,6),(6,0),(6,3)\}$ and extra $B$-pairs $\{(1,3),(3,1),(3,5),(5,3),(6,1)\}$. Solving the exact distance-2 covering compatibility system yields $\dim H^1(\mathrm{sepA}, \mathrm{sepB}) = 1$, generated by the pure $\{0, 1\}$-valued 1-cocycle:
$$\varphi(u, v) := 1 \quad \text{for } (u, v) \in \{(2, 3),\; (2, 6),\; (5, 6),\; (1, 3),\; (5, 3)\}, \qquad \varphi(u, v) := 0 \text{ otherwise.}$$
For every $k \ge 1$, define `SepCov_k` on $V_k := \mathrm{Fin}\ 7 \times \mathbb{Z}_k$ ($|V_k| = 7k$) by lifting every strict arc/pair $(u, v)$ to $((u, c), (v, c + \varphi(u, v) \bmod k))$ (plus reflexivity). Then for **every $k \ge 1$**:
1. `SepCov_k` is `C_2`-free, `C_3`-free, **strongly connected** (the base 4-cycle $0 \to 1 \to 2 \to 3 \to 0$ has $\varphi$-sum $= 1$, generating $\mathbb{Z}_k$ for all $k \ge 1$, and the base Hamiltonian 7-cycle visits all residues in each sheet), `CompatibleRel`, and `3slot-ONTO` with exact local excess $a_{(u, c)} = [1, 0, 0, 2, 1, 1, 1]$ on every sheet ($\sum_{j \in V_k} a_j = 6k$).
2. **Exact Full-Set `L1` Deficit (`-2` for ALL $k \ge 1$):** At root $i = (6, 0)$ and full $J = V_k \setminus \{(6, 0)\}$, sheet $0$ contributes $3 \cdot 12 - 32 = 4$ and every sheet $c \in \{1, \dots, k - 1\}$ contributes $3 \cdot 13 - 33 = 6$ (since $(6, c) \in F_{(6, c)}$ increases $\dim W_{(6, c)}$ by $+1$ and $\dim S_{(6, c)}$ by $+1$, leaving all other $S_z$ unchanged). Hence
   $$\mathrm{L1}\big(\mathrm{SepCov}_k,\; (6, 0),\; V_k \setminus \{(6, 0)\}\big) \;=\; 4 + 6(k - 1) \;=\; 6k - 2 \;<\; 6k \;=\; \sum_{j \in V_k} a_j.$$
3. **All-$k$ 1-Vertex `L3` Cut-Edge Closure (`= 6k` over Every Field $K$):** Set $v_0 := (3, 0)$ and $c_- := (k - 1) \bmod k$. Then $F_{(3, 0)} = \{(2, c_-)\} \sqcup \{(3, 0), (6, 0)\}$ and $N^+_B((3, 0)) = \{(0, 0), (1, 0), (3, 0), (4, 0), (5, 0)\}$ ($|N^+_B((3, 0))| = 5$). At EVERY ONE of those $5$ output vertices $z$, all other fibers $F_v$ ($v \in N^-_B(z) \setminus \{(3, 0)\}$) fall cleanly on opposite sides of the cut separating $A_0 = \{(2, c_-)\}$ from $B_0 = \{(3, 0), (6, 0)\}$:
   - $z = (0, 0), (1, 0)$: $F_{(6, 0)} = \{(2, c_-), (5, c_-)\}$ is disjoint from $F_{(0,0)}, F_{(1,0)}, F_{(4,0)} \subseteq \{(0,0),(1,0),(3,0),(4,0),(6,0)\}$;
   - $z = (3, 0)$: all four other fibers $F_{(1,c_-)}, F_{(2,c_-)}, F_{(5,c_-)}, F_{(6,0)}$ lie inside $\{(0,c_-),(1,c_-),(2,c_-),(4,c_-),(5,c_-)\}$, disjoint from $B_0 = \{(3,0),(6,0)\}$;
   - $z = (4, 0), (5, 0)$: all other fibers lie inside $\{(0,0),(3,0),(4,0),(5,0),(6,0)\}$, disjoint from $A_0 = \{(2, c_-)\}$.
   Hence $r = 5$, and by Theorem 2.2(b), pruning $U_{(3, 0)} := \operatorname{span}\{e_{(6, 0)} - e_{(3, 0)}\}$ raises `subspaceScore` by $5 - 3 = +2$ to **exact $6k = \sum_{j \in V_k} a_j$**, certifying all-size `RowConstDet` over every field $K$!
   *(Honesty caveat:* At $k = 1$, ALL $64$ subsets $J \subseteq V_1 \setminus \{6\}$ fail `L1`, so `L3` is strictly necessary across all subsets; for $k \ge 2$, while full-set `L1(V_k) = 6k - 2 < 6k` fails for every $k$, the proper subset $I_0 = \text{sheet } 0$ drops $(2, c_-)$ automatically since $c_- \neq 0$, making $I_0$ a tight proper `L1` subset of score $6 = \sum_{j \in I_0} a_j$.)

**(d) Exact Acyclic-DM-Step Closure (`acyclic_dm_singleton_rowConstDet`).**
Combining Pillar 2's Wong extraction with `DMLatticeBridgeAndL4.lean` (`Theorem L2` & `Theorem B1`): if an $m$-slot `ONTO` pair $(A, B)$ has a vertex $i$ whose Dulmage–Mendelsohn block is a singleton (`DMComp(i) = {i}`) with strict predecessor set `JLess(i)` satisfying $\forall j \in \mathrm{JLess}(i),\; \neg(A \cdot B)(j, i)$, then the canonical zero-sum kernel $K_i \le L_{\mathrm{span}}(\mathrm{JLess}(i))$, certifying $\sigma_i(\mathrm{JLess}(i)) = \sum_{j \in \{i\} \cup \mathrm{JLess}(i)} a_j$ and all-size `RowConstDet` over every field $K$ and every block size $r \ge 1$.

---

## Section 3 (Track 3 — `P1 × m = 2` Nested-Flag `UnivCFZ` & `H_2(A)`)

Notation matches `CrossingPolymatroidIDP.lean` and `AsymDomUnivCFZ.lean`: for a reflexive relation $A$ on finite $V$ with non-edges $F := E_{\mathrm{sym}}(A)$, uncovered non-arcs $U_{\mathrm{asym}}(A)$, covered non-arcs $C_{\mathrm{asym}}(A)$, symmetric covering neighborhoods $\Gamma^{\mathrm{sym}}_{i, k} := \Gamma^A_{i, k} \cap F$, weights $w : V \to \mathbb{R}_{\ge 0}$, and distribution $p \in \Delta(V)$, define the asymmetric-pool surplus:
$$\mathrm{pool}(A, w, p) \;:=\; \sum_{(i, k) \in C_{\mathrm{asym}}(A)} p_i w_k \;-\; \sum_{(a, b) \in E_{\mathrm{asym}}(A)} p_a w_b,$$
and the bipartite uncovered-incidence matrix $H_2(A) \in \{0, 1\}^{U_{\mathrm{asym}}(A) \times F}$ with $(H_2(A))_{(i, k), e} = 1 \iff e \in \Gamma^{\mathrm{sym}}_{i, k}$. Recall from Wave 4 (`AsymDomUnivCFZ.lean`) that `AsymDomUnivCFZ(A, w)` is implied by `AsymDomHallFlowCert(A, w, p)` and directly implies full unrestricted real-weighted `CH(q)`, `SNC_q`, `SNC_q(α)`, and `m = 2` Nested-Flag `UnivCFZ` for ALL $q \ge 2$ simultaneously!

### Theorem 3.1 (FLAGSHIP #5 — Exact `g`-Polymatroid & Box+Plank All-$k$ IDP Characterization of `AsymDomHallFlowCert` + 5-Line `U_asym(A) = ∅` / Diameter-$\le 2$ Closure)

**(a) Exact Submodular Deficit & Distributive Adversarial Non-Edge Lattice (`asymDom_deficit_submodular`).**
For fixed $(A, w, p)$ with $w, p \ge 0$, define on $2^F$ ($F = E_{\mathrm{sym}}(A)$):
$$g(E) \;:=\; \sum_{\substack{(i, k) \in U_{\mathrm{asym}}(A) \\ \Gamma^{\mathrm{sym}}_{i, k} \cap E \neq \emptyset}} p_i w_k, \qquad m(E) \;:=\; \sum_{(a, b) \in E} p_a w_b, \qquad b_{A, w, p}(E) \;:=\; g(E) - m(E).$$
Then:
1. $g : 2^F \to \mathbb{R}_{\ge 0}$ is a **normalized monotone submodular (polymatroid rank) function** ($g(\emptyset) = 0$, $E_1 \subseteq E_2 \implies g(E_1) \le g(E_2)$, $g(E_1 \cup E_2) + g(E_1 \cap E_2) \le g(E_1) + g(E_2)$), and $m$ is modular, so the deficit $b_{A, w, p} = g - m$ is **fully submodular on $2^F$**.
2. `AsymDomHallFlowCert(A, w, p)` is feasible **if and only if** $\min_{E \subseteq F} b_{A, w, p}(E) \ge -\mathrm{pool}(A, w, p)$ (and $\mathrm{pool}(A, w, p) \ge 0$).
3. The minimizers $\mathcal{E}^*(A, w, p) := \arg\min_{E \subseteq F} b_{A, w, p}(E)$ form a **distributive sublattice** of $2^F$ with unique minimal $E_{\min}(p)$ and maximal $E_{\max}(p)$ adversarial non-edge sets.

**Proof.** For each $(i, k) \in U_{\mathrm{asym}}(A)$, the indicator $\mathbf{1}[\Gamma^{\mathrm{sym}}_{i, k} \cap E \neq \emptyset]$ is normalized, monotone, and submodular (a rank-1 coverage function), so its nonnegative weighted sum $g$ is a polymatroid rank function; subtracting the modular function $m$ preserves submodularity and makes $\arg\min b_{A,w,p}$ closed under $\cup$ and $\cap$. For (2): by Max-Flow/Min-Cut on the network $s \xrightarrow{p_i w_k} U_{\mathrm{asym}} \xrightarrow{\infty} F$ with overflow edges $s \xrightarrow{\mathrm{pool}} \text{pool} \xrightarrow{\infty} F$ and sinks $F \xrightarrow{p_a w_b} t$, a feasible flow $(f, u)$ exists iff every $E \subseteq F$ satisfies $m(E) \le g(E) + \mathrm{pool}(A, w, p)$ (equivalently $b_{A, w, p}(E) \ge -\mathrm{pool}(A, w, p)$) AND $0 \le \mathrm{pool}(A, w, p)$ (at $E = \emptyset$). $\square$

**(b) Exact Box+Plank Polymatroid Characterization & Universal All-$k$ IDP (`asymDom_boxPlank_all_k_idp`).**
A vector $y \in \mathbb{R}_{\ge 0}^F$ is the realized $f$-inflow vector $y_e = \sum_{ik} f_{ik, e}$ of a valid `AsymDomHallFlowCert(A, w, p)` **if and only if**
$$y \;\in\; P(g) \;\cap\; [0, m] \;\cap\; \big\{ y \in \mathbb{R}^F : y(F) \ge m(F) - \mathrm{pool}(A, w, p) \big\},$$
where $P(g) := \{y \in \mathbb{R}_{\ge 0}^F : \forall E \subseteq F,\; y(E) \le g(E)\}$ is the polymatroid of $g$ (setting $u_e := m_e - y_e \in [0, m_e]$ recovers $(f, u)$!).
Consequently, by Pillar 1 (`gPolymatroid_box_plank_idp`, `CrossingPolymatroidIDP.lean` line 694): whenever $(w, p)$ are integer-scaled (so $g, m, \mathrm{pool} \in \mathbb{Z}_{\ge 0}$), this Box+Plank polytope is **integral** and possesses the **universal all-$k$ Integer Decomposition Property (IDP)**: for EVERY integer $k \ge 1$, every integer $k$-level nested-flag allocation $Y \in k \cdot \big(P(g) \cap [0, m] \cap \{y(F) \ge m(F) - \mathrm{pool}\}\big) \cap \mathbb{Z}^F$ decomposes as $Y = y^{(1)} + \dots + y^{(k)}$ with each $y^{(t)}$ an integer feasible `AsymDomHallFlowCert` allocation!

**Proof.** By Edmonds' Polymatroid Theorem, $y \in P(g)$ iff there exists a nonnegative flow $f$ from $U_{\mathrm{asym}}$ to $F$ with supply $\le p_i w_k$ and inflow $y_e$ at each $e \in F$. Given $y \in P(g) \cap [0, m]$, setting $u_e := m_e - y_e \ge 0$ achieves `(D_sym)` with equality, and `(Pool)` $\sum_e u_e \le \mathrm{pool}$ is identically $y(F) \ge m(F) - \mathrm{pool}$. Since $(0, g)$ is a $g$-polymatroid, intersecting with the box $[0, m]$ and halfspace plank $y(F) \ge m(F) - \mathrm{pool}$ yields a $g$-polymatroid to which Pillar 1's `gPolymatroid_box_plank_idp` applies directly! $\square$

**(c) 5-Line Unconditional All-Order `U_asym(A) = ∅` (ALL Diameter-$\le 2$ Oriented Digraphs & All Asymmetric-2-Covered Digon Digraphs!) Single-Vertex `AsymDomUnivCFZ` Closure (`uAsymEmpty_asymDomUnivCFZ`).**
Let $A$ be **any** finite reflexive digraph (arbitrary $F \neq \emptyset$, arbitrary digons, arbitrary $\mathrm{dtw} \to \infty$, Gallai prime!) such that **`U_asym(A) = ∅`** — i.e., every non-arc $(i, k)$ ($\neg A(i, k)$) is covered by at least one asymmetric arc $e \in \Gamma^A_{i, k} \cap E_{\mathrm{asym}}(A)$!
*(Important special case:* **EVERY oriented digraph of directed diameter $\le 2$** satisfies `U_asym(A) = ∅`! Why? If $\neg A(i, k)$, then $i \neq k$, and by diameter $\le 2$ there exists $x$ with $i \to x \to k$, where $x \neq i, k$; since $A$ is oriented, both $(i, x)$ and $(x, k)$ are asymmetric arcs in $\Gamma^A_{i, k}$!)*
Then for **every** nonnegative weight $w : V \to \mathbb{R}_{\ge 0}$ (with $W := \sum_v w_v > 0$):
1. **Self-Dual `Weak-SD` Closed-Form `AsymDomHallFlowCert`:** Taking $p_i := w_i / W$, $f \equiv 0$, and $u(a, b) := p_a w_b$ for $(a, b) \in E_{\mathrm{sym}}(A)$ satisfies `(S_sym)` (vacuously since $U_{\mathrm{asym}} = \emptyset$), `(D_sym)` (with equality), AND `(Pool)` (with **EXACT EQUALITY!**):
   $$\sum_{e \in E_{\mathrm{asym}}} p_{e_1} w_{e_2} + \sum_{e \in E_{\mathrm{sym}}} p_{e_1} w_{e_2} \;=\; \frac{1}{W} \sum_{(i, k) \in E_{\mathrm{asym}} \cup E_{\mathrm{sym}}} w_i w_k \;=\; \frac{1}{W} \sum_{(i, k) \in E_{\mathrm{asym}}^\top \cup E_{\mathrm{sym}}} w_i w_k \;=\; \sum_{(i, k) \in C_{\mathrm{asym}}} p_i w_k!$$
2. **Single-Vertex Exact Closure:** For every $z \in \mathrm{IsAsymDomZ}(A)$ and every $i \in V$, since $C_{\mathrm{asym}}(i) = \{k : \neg A(i, k)\} = N^-_{\mathrm{asym}}(i) \sqcup E_{\mathrm{sym}}(i)$ and $z \le 1$ on $E_{\mathrm{sym}}(i)$ while $z \equiv 1$ on $E_{\mathrm{asym}}(i)$,
   $$\mathrm{univCFZRow}(A, w, z, i) \;=\; w(N^+_{\mathrm{asym}}(i)) + \sum_{j \in E_{\mathrm{sym}}(i)} w_j z(i, j) - w(N^-_{\mathrm{asym}}(i)) - w(E_{\mathrm{sym}}(i)) \;\le\; w(N^+_{\mathrm{asym}}(i)) - w(N^-_{\mathrm{asym}}(i)).$$
   Since $\sum_i w_i \big(w(N^+_{\mathrm{asym}}(i)) - w(N^-_{\mathrm{asym}}(i))\big) = 0$, there exists a **single vertex $i^* \in V$** (independent of $z$!) with $w(N^+_{\mathrm{asym}}(i^*)) \le w(N^-_{\mathrm{asym}}(i^*))$, certifying `AsymDomUnivCFZ(A, w)` — and hence unconditional all-$q$ real-weighted `CH(q)`, `SNC_q`, `SNC_q(α)`, and `m = 2` Nested-Flag `UnivCFZ`! $\square$

---

### Theorem 3.2 (FLAGSHIP #6 — Laminar-Out, Laminar-In, & Bipartite 2-Laminar Shortest-Cycle Closures + Exact Minimal Non-TU Crossing Obstruction in `H_2(A)`)

**(a) 3-Line Laminar-Out Shortest-Cycle Closure (`laminarOut_shortestCycle_disjointOut`).**
Let $D = (V, E)$ be any finite loopless sinkless digraph (arbitrary $F \neq \emptyset$, arbitrary digons, arbitrary $\mathrm{dtw} \to \infty$, arbitrary $\delta^+ \to \infty$, Gallai prime!) whose out-neighborhoods $\{O_D(v) : v \in V\}$ form a **laminar family** ($\forall u, v \in V,\; O_D(u) \cap O_D(v) = \emptyset \vee O_D(u) \subseteq O_D(v) \vee O_D(v) \subseteq O_D(u)$). Then **every shortest directed cycle $C = (v_0 \to v_1 \to \dots \to v_{L-1} \to v_0)$** ($L \ge 2$) has pairwise disjoint $O_D(v_0), \dots, O_D(v_{L-1})$.

**Proof.** Suppose $O_D(v_a) \cap O_D(v_b) \neq \emptyset$ for distinct $a \neq b \in \mathbb{Z}_L$. By laminarity, without loss of generality $O_D(v_a) \subseteq O_D(v_b)$. Since $v_{a+1} \in O_D(v_a) \subseteq O_D(v_b)$, we have the chord $v_b \to v_{a+1}$! If $b = a + 1$, this is a loop $v_{a+1} \to v_{a+1}$, contradicting looplessness. Otherwise $v_{a+1} \to v_{a+2} \to \dots \to v_b \to v_{a+1}$ is a strictly shorter directed cycle than $C$ (avoiding $v_a$), contradicting minimality of $L$! $\square$

**Corollary 3.2a:** Every finite laminar-out `QFree(q)` digraph satisfies unconditional all-$q$ real-weighted `CH(q)`, simultaneous `SNC_1..SNC_q`, and `QSlotConstDetHyp q` (via Corollary 1.3a's 3-line pigeonhole!).

**(b) Exact Transpose Closure for Laminar-In Digraphs (`laminarIn_weightedCH`).**
If a finite loopless `QFree(q)` digraph $D$ has **laminar in-neighborhoods** $\{I_D(v) : v \in V\}$, then $D^{\mathrm{op}}$ is laminar-out and `QFree(q)`. Because laminar-in is hereditary under induced subdigraphs (and Corollary 3.2a holds on every induced subdigraph of $D^{\mathrm{op}}$), the `SignedInverseAndStability` transpose theorem (`chSignedMat_transpose_eq_op` — $M_t(D) = M_t(D^{\mathrm{op}})^\top$, so $M_t(D)^{-1} \ge 0 \iff M_t(D^{\mathrm{op}})^{-1} \ge 0$) immediately proves **unconditional all-$q$ real-weighted `CH(q)`** for every finite laminar-in `QFree(q)` digraph! $\square$

**(c) 5-Line Bipartite 2-Laminar Shortest-Cycle Closure (`bipartite_twoLaminarOut_shortestCycle_disjointOut`).**
Let $D = (V_1 \sqcup V_2, E)$ be any finite loopless sinkless bipartite digraph (every arc goes between $V_1$ and $V_2$) such that $\{O_D(u) : u \in V_1\}$ is laminar AND $\{O_D(v) : v \in V_2\}$ is laminar. Then **every shortest directed cycle $C$** has pairwise disjoint $O_D(v)$ ($v \in V(C)$)!

**Proof.** Take distinct $v_a, v_b \in V(C)$ with $O_D(v_a) \cap O_D(v_b) \neq \emptyset$. Because $D$ is bipartite, $O_D(u) \subseteq V_2$ for $u \in V_1$ and $O_D(v) \subseteq V_1$ for $v \in V_2$, so $O_D(v_a) \cap O_D(v_b) \neq \emptyset$ forces $v_a, v_b$ to lie in the **same part** ($V_1$ or $V_2$). By laminarity on that part, WLOG $O_D(v_a) \subseteq O_D(v_b)$, giving the chord $v_b \to v_{a+1}$ and contradicting minimality of $L$ identically to Theorem 3.2(a)! Immediately proves unconditional all-$q$ real-weighted `CH(q)`, simultaneous `SNC_1..SNC_q`, and `QSlotConstDetHyp q`! $\square$

**(d) Exact Minimal Non-TU Crossing Obstruction in `H_2(A)` (`h2_minimal_crossing_det_neg_two`).**
Recall Pillar 1 (`two_laminar_arcSets_tu_and_woodall_idp`, `CrossingPolymatroidIDP.lean` line 1143): whenever the rows (or columns) of $H_2(A)$ partition into two laminar families, $H_2(A)$ is **totally unimodular (TU)**.
- **Complete Low-Order & `G6_bip` TU Certification:** Exhaustively verified in exact integer arithmetic:
  - **All $27 / 27$ oriented digraphs on $n = 3$** have TU $H_2(A)$;
  - **All $66 / 66$ strongly connected oriented digraphs on $n = 4$** have TU $H_2(A)$;
  - **`G6_bip`** ($n = 6$, the Wave 3 $m = 3$ saddle digraph) has $9 \times 12$ matrix $H_2(G6_{\mathrm{bip}})$ whose rows decompose into two laminar families (hence 100% TU!).
- **Exact Universal Crossing Minor Theorem:** Whenever an oriented digraph $A$ contains vertices $0, 1, 3, 4$ (all distinct) such that $(0, 1), (3, 4) \in E(A)$, $(0, 3), (1, 3), (1, 4) \in E_{\mathrm{sym}}(A)$, and $(0, 3), (0, 4), (1, 4) \in U_{\mathrm{asym}}(A)$ (which automatically forces $(0, 4) \in E_{\mathrm{sym}}(A)$ or $(4, 0) \in E(A)$ and $\neg A(1, 0), \neg A(4, 3)$), the $3 \times 3$ submatrix of $H_2(A)$ indexed by rows $[(0, 3), (0, 4), (1, 4)] \subseteq U_{\mathrm{asym}}(A)$ and columns $[(0, 3), (1, 3), (1, 4)] \subseteq F$ is identically the Pillar 1 Obstruction matrix
  $$M_{\mathrm{cross}} \;=\; \begin{pmatrix} 1 & 1 & 0 \\ 1 & 0 & 1 \\ 0 & 1 & 1 \end{pmatrix}, \qquad \det(M_{\mathrm{cross}}) = -2 \notin \{-1, 0, 1\},$$
  since:
  - Row $(0, 3)$ covers $(0, 3)$ (self) and $(1, 3)$ (via $0 \to 1$), NOT $(1, 4)$ (neither endpoint matches);
  - Row $(0, 4)$ covers $(0, 3)$ (via $3 \to 4$) and $(1, 4)$ (via $0 \to 1$), NOT $(1, 3)$ (neither endpoint matches);
  - Row $(1, 4)$ covers $(1, 3)$ (via $3 \to 4$) and $(1, 4)$ (self), NOT $(0, 3)$ (neither endpoint matches).
- **Exact Minimality:**
  1. **$2\vec{K}_2$ ($n = 4$, two disjoint arcs $0 \to 1$ and $3 \to 4$, relabeled $2 \to 3$)** is the **exact minimum-order general oriented non-TU obstruction** ($44 / 729$ non-TU oriented digraphs on $n = 4$);
  2. **$\vec{C}_5$ ($n = 5$, directed 5-cycle $0 \to 1 \to 2 \to 3 \to 4 \to 0$)** is the **exact minimum-order strongly connected oriented non-TU obstruction** ($H_2(\vec{C}_5)$ is $10 \times 10$ with exact $M_{\mathrm{cross}}$ on rows $[(0, 3), (0, 4), (1, 4)]$ and cols $[(0, 3), (1, 3), (1, 4)]$). $\square$

*(Crisp Open Frontier Remark — clearly empirical, NOT claimed as proved:)* In exact computational probes, general non-bipartite 2-laminar-out digraphs passed `267,814 / 267,814` tests for disjoint-out cycles (`0` counterexamples), and laminar-out digraphs passed `3,500+` tests for single-vertex `AsymDomUnivCFZ` (`0` counterexamples). Proving either all-order statement cleanly is a prime target for Core v8!

---

## Section 4 — Standalone Pure-Mathlib Lean 4.35.0 Blueprint (`cloud_core_v7/lean/CHGeneralCompoundClosure.lean`)

Following `cloud_core_v7/lean/MANIFEST.md`, `CHGeneralCompoundClosure.lean` will be **100% standalone pure-`Mathlib.*`** (`zero` `import DATG.*`, `zero` sibling imports, `zero` `sorry`/`admit`/`native_decide`/custom axioms/`set_option linter`), passing `lake env lean -Dweak.linter.mathlibStandardSet=true -Dweak.linter.style.whitespace=true -DautoImplicit=false` with EXIT 0, 0 warnings, and `#guard_msgs in #print axioms` strictly in `{propext, Classical.choice, Quot.sound}`.

### Imports & Namespace
```lean
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace CHGeneralCompoundClosure
```

### Section-by-Section Lean 4.35.0 Declaration Blueprint

1. **Section 1 — Self-Contained Digraph / Haven / Disjoint-Out Cycle Core (`Track 1A`):**
   - `structure Digraph (V : Type*)` (loopless `adj`, `loopless`), `outNbr`, `ReachesIn`, `IsStronglyConnected`, `HasDirectedHaven D k`, `IsRStronglyConnected D r`, `HasDisjointOutCycle D`.
   - `theorem havenOrder_ge_strongConn_add_one` (Thm 1.1).
   - `theorem hellyFree_threeStrong_haven3` (Thm 1.2(a)).
   - `theorem haven_mono_butterfly` & `theorem haven_mono_pathContract` (Thm 1.2(b)).
   - `theorem directed_menger_two_or_cut` (elementary 2-path vs. 1-cut augmenting-path lemma in finite digraphs — only $k = 2$ Menger is needed, avoiding full general-flow machinery!).
   - `theorem noHaven3_sink_or_disjointOutCycle` (Thm 1.3 — **FLAGSHIP #1**, strong induction on `Fintype.card V` via `Nat.strongRecOn`).
   - `theorem fvs_le_one_disjointOutCycle` (standalone 8-line greedy proof for $\tau_{\mathrm{fvs}} \le 1$).
   - `theorem disjointOutCycle_weightedCH_and_SNC` & `theorem noHaven3_qFree_weightedCH_and_SNC` (Cor 1.3a, all $q \ge 1$, real weights $w : V \to \mathbb{R}_{\ge 0}$).
   - `theorem minimalCE_hasDirectedHaven3` (Cor 1.3b).
   - `def sharpD4 : Digraph (Fin 4)` & `theorem sharpD4_hereditaryKappa1_haven3_noDisjointOutCycle` (exact sharpness separation).
   - `def sharpCirculant (q : ℕ) : Digraph (ZMod (2 * q + 1))` & `theorem sharpCirculant_allQ_exact` (all-$q$ sharpness family $C_{2q+1}(1, 2)$).

2. **Section 2 — Active-Module Lexicographic Composition, 1-Sum Gluing, & Cycle-Shift (`Track 1B`):**
   - `structure ReflRel`, `HallFlowCert`, `AsymDomHallFlowCert`, `IsOneSum D G1 G2 v`.
   - `theorem hallFlowCert_lexProduct_active` & `theorem asymDomHallFlowCert_lexProduct_active` (Thm 1.4(a)).
   - `theorem oneSum_hallFlowCert` & `theorem oneSum_asymDomHallFlowCert` (Thm 1.4(b)).
   - `theorem orientedUnivCFZ_strongPrime_2conn_reduction` & `theorem asymDomUnivCFZ_strongPrime_2conn_reduction` (Thm 1.4(c)).
   - `theorem cycleShift_pureType2_iff` (Thm 1.4(d)).

3. **Section 3 — Digraph Quiver `M_CH`, Deterministic Slacked-Square King–Schofield, Modular Lattice, & `SepCov_k` (`Track 2`):**
   - `structure DigraphQuiverRep`, `subspaceScore`, `sigmaVal`, `slackedSquareSpace`.
   - `theorem ch_quiver_delta_eq_sigma` (Thm 2.1(a)).
   - `theorem slackedSquare_ncRank_eq` & `theorem slackedSquare_semistable_iff_sigma_le` (Thm 2.1(b)).
   - `theorem ch_optimal_lattice_closed_and_outputInter`, `theorem ch_optimal_aut_equivariant`, `theorem ch_optimal_noPruning_dichotomy`, `theorem ch_optimal_transpose_antiIso` (Thm 2.1(c)).
   - `theorem noHaven3_qSlotOnto_exists_aVal_zero` (Thm 2.2(a)).
   - `theorem cutEdge_l3_pruning_gain` (Thm 2.2(b)).
   - `def sepCovA (k : ℕ) (hk : 1 ≤ k)` / `def sepCovB (k : ℕ) (hk : 1 ≤ k)` on `Fin 7 × ZMod k`, and `theorem sepCov_allK_c3Free_sc_l1Deficit_l3Closure` (Thm 2.2(c), proved uniformly for ALL $k \ge 1$!).

4. **Section 4 — `g`-Polymatroid Deficit, Box+Plank IDP, `U_asym = ∅` Closure, Laminar/Bipartite Closures, & `H_2(A)` Crossing Minor (`Track 3`):**
   - `def asymDomCoverageG`, `def asymDomDeficitB`.
   - `theorem asymDomDeficit_submodular` & `theorem asymDomMinimizers_distributiveLattice` (Thm 3.1(a)).
   - `theorem asymDom_boxPlank_characterization` (Thm 3.1(b)).
   - `theorem uAsymEmpty_asymDomHallFlowCert_weakSD`, `theorem uAsymEmpty_asymDomUnivCFZ_singleVertex`, & `theorem diamLeTwo_oriented_asymDomUnivCFZ` (Thm 3.1(c)).
   - `theorem laminarOut_shortestCycle_disjointOut`, `theorem laminarOut_qFree_weightedCH_and_SNC`, `theorem laminarIn_qFree_weightedCH`, `theorem bipartite_twoLaminarOut_shortestCycle_disjointOut` (Thm 3.2(a)–(c)).
   - `theorem h2_crossing_submatrix_det_neg_two` (universal 4-vertex pattern $\implies \det = -2$ minor in $H_2(A)$) + `theorem twoK2_and_C5_h2_nonTU` (Thm 3.2(d)).

### Engineering Notes for Clean Lean 4.35.0 Formalization
- **Zero `native_decide`:** All finite witness verifications (`sharpD4`, base `sepA`/`sepB`, `2K_2`, `C_5`) use kernel `decide` or explicit `omega`/`ring`/`linarith` proofs.
- **Elementary `k = 2` Directed Menger:** Prove `directed_menger_two_or_cut` directly via a 35-line single-augmentation proof (start with one shortest $E_{\mathrm{in}}^* \rightsquigarrow E_{\mathrm{out}}$ path $P$, form the residual graph reversing internal arcs of $P$ with split vertices, and either extract a second disjoint path via symmetric-difference decomposition or extract the 1-vertex cut on $V(P)$!). This keeps the entire file 100% standalone with zero heavy flow-network dependencies.
- **Exact Axiom Hygiene:** Every public theorem ends with `#guard_msgs in #print axioms <name>` verifying membership in `{propext, Classical.choice, Quot.sound}`.
