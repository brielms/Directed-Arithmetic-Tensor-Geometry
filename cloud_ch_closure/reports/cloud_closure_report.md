# Cloud Autonomous Research & Formalization Report: Unrestricted Closure Machinery for Caccetta–Häggkvist `CH(3)` / `CH(q)`

**Branch:** `cloud/ch-closure` (strictly isolated under `cloud_ch_closure/`, zero modifications to existing `DATG/` or `studies/` files)  
**Toolchain:** Lean `v4.35.0` (Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`), Python 3.12 (`audit_zero_float.py` verified)  
**Scope:** Four zero-overlap missions targeting full unrestricted `CH(3)` / `CH(q)`, Weighted `SNC_3`, and `QSlotConstDetHyp 3` (no small-class filler, no epsilon-chiseling, zero overlap with the 14 killed dead ends or the 4 parallel local runs).  
**Wave-2 Continuation:** See `cloud_ch_closure/reports/wave2_closure_report.md` for all Wave-2 breakthroughs (refutation of `(M_arc)` / `(M_3vertex)` on $H_2$, survival of `(M_C4)` & Universal Coupled CFZ, All-$d$ Symplectic Quadrilemma, exact DM Tight-Lattice Bridge, char-free `L4 > L3`, and complete proof + Lean 4.35 formalization of the `I_3 = 0` Rigidity Super-Theorem).

---

## Executive Summary

| Mission | Core Target | Definitive Outcome | New Proved Theorems / Exact Separations | Verification Status |
|---|---|---|---|---|
| **Mission 1** | Theorem C linear pencil $\mathcal{D}_r$ & $\sigma_i(J)$ subspace witness theory | Complete 6-level witness hierarchy; exact arc-pruning mechanism isolated; zero nc-rank gaps found | **Theorem A+** (`d_root ≥ 0`), **Exact Hypergraph-Component Full-$W$ Formula**, **7v `L3 > L1` Arc-Pruning Separation** (`all 64/64 J` & `128/128 L2` fail, 1 pruned arc hits `6 = ∑ a_j`), `0/360` nc-rank gaps | Exact `F_p`/`Fraction` (`verify_cloud_closure.py`) + **Lean 4.35** (`NcRankPencil.lean`, `TheoremAPlusAndHierarchy.lean`) |
| **Mission 2** | Eq. (12) Fractional Adaptive-$B$ minimax Statement `(M)` & `(M_single)` | **`(M)` & Single-Arc `(M_arc)` survived 100% of attacks (`0` counterexamples)**; **`(M_single)` completely refuted** (weighted min `n=6`, unweighted `n=12`, VT `N_3`); fiberwise lifts killed; Universal Coupled CFZ discovered (`0/6,600+`) | **Universal Fiberwise Lift No-Go on $C_4$**, **Exact Support-Coupling Law**, **Submodular Uncrossing & Independent-Blowup Reduction**, **5 minimal `(M_single)` refutations + single-arc duals**, **`G_9` No-Universal-$p^*$ & Type-2-only failures**, **`obs6` `AB`-only & `Diff-A` sharpness** | Exact `Fraction` (`verify_cloud_closure.py`, `m2_red_verify_exact.py`) + **Lean 4.35** (`AdaptiveBBridge.lean`, `AdaptiveBNoGoAndUncrossing.lean`) |
| **Mission 3** | 6v §7 obstruction (`Obs6`), $f_3$-conditioned $q=3$ BCCT, & two-relation residual charging | **New unconditional asymmetric two-relation weighted BCCT proved** + sharp `n=3` separation from CFZ `k=1`; $q=3$ global-min sign-inversion proved; **all 6 `H-TwoRel-Gap` variants & all $f_3$ relaxations refuted** | **Theorem M3-Blue-1** (Asymmetric Two-Relation Real-Weighted BCCT + All-`(p,q,k)` Endomorphism), **Sharp `n=3` CFZ `k=1` Separation** (`79<94`, `45<55`), **Unconditional $(RA) \cap (RA^2)^T = \Delta$ & Telescoping Sign-Inversion**, **9 minimal refutations `CE1–CE6c`** | Exact `Fraction` (`verify_cloud_closure.py`, `m3_blue_exact_verify.py`, `m3_red_verify_all.py`) + **Lean 4.35** (`WeightedBCCT.lean`, `AsymTwoRelBCCT.lean`) |
| **Mission 4** | Isolated kernel-verified Lean 4.35.0 formalization (`cloud_ch_closure/lean/`) | **6 standalone pure-Mathlib modules** compiled under strict linters (`mathlibStandardSet`, `style.whitespace`, `autoImplicit=false`) | Full Theorem A & B, Theorem C all-size pencil, Theorem A+ & 7v `L3 > L1`, Eq. (12) Bridge, M2 No-Go/Uncrossing/Blowup/Separations, Asymmetric Two-Relation BCCT + All-`(p,q,k)` + `q=3` Sign-Inversion | Exit `0`, `0` warnings, `0` `sorry`/`native_decide`, all `#guard_msgs in #print axioms` $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$ |

---

## Mission 1 — Exact Noncommutative-Rank Linear Pencil $\mathcal{D}_r$ & Subspace Witness Theory ($\sigma_i(J)$)

### 1.1 Exact Calibration & Solver Verification
Using exact modular Gaussian elimination over two independent large primes ($p_1 = 10^9 + 7$, $p_2 = 10^9 + 9$), exact rational rank over $\mathbb{Q}$, Wong-sequence shrunk-subspace extraction, and CP-SAT, we calibrated $\mathcal{D}_r$ against all three benchmark checks of Theorem C on the reflexive 4-cycle $C_4$ ($r = 1, 2, 3$):

| Instance on $C_4$ | Parameters | Target $\sum_{j \in I} a_j$ | Exact $\operatorname{corank}(\mathcal{D}_r) / r$ ($r = 1, 2, 3$) | $\sigma_0(\{1,2,3\})$ | Verdict |
|---|---|---:|---:|---:|---|
| $C_4, B = A$ | $m = 3, \text{root}=0$ | $4$ | $3$ | $3$ | **FAIL** ($3 < 4$) |
| $C_4, B = A + (0,2)$ | $m = 3, \text{root}=0$ | $3$ | $3$ | $3$ | **PASS** ($3 = 3$) |
| $C_4, B = A^2$ | $m = 4, \text{root}=0$ | $4$ | $3$ | $3$ | **FAIL** ($3 < 4$) |

All three calibrations matched Theorem C identically at every block size $r \in \{1, 2, 3\}$ over both primes (and the $B = A + (0,2)$ vs. $B = A$ calibration is certified in-kernel over every field $K$ in `NcRankPencil.lean`).

### 1.2 New Structural Theorems Proved in Mission 1

#### Theorem 1.1 (Theorem A+ — Sharpened Rooted-Set Deficit, All $q \ge 2$)
Let $(A, B)$ be a reflexive compatible pair ($A \cap B^T = \Delta$, $iB \setminus \{i\} \subseteq N_i B$), $m \ge 2$, $k = m - 1$, root $i \in V$, and $X \subseteq V$ a **rooted** set at $i$ ($i \in X$ and $i \notin (X \setminus \{i\}) A$). Set $J := X \setminus \{i\}$, $X_I := N_i \cup JA = XA \setminus \{i\}$, and $Y_I := X_I B$. Define the sharpened rooted deficit:
$$d_{\mathrm{root}}(X, i) \;:=\; m |XA \setminus \{i\}| - |(XA \setminus \{i\}) B| - k |X \setminus \{i\}| \;=\; d(X) - \mathbf{1}_{\,i \in (XA \setminus \{i\}) B}.$$
Then:
1. $d_{\mathrm{root}}(X, i) \ge 0$ whenever an invertible normalized $m$-slot solution exists;
2. Taking full zero-sum spaces $U_v = W_v$ for all $v \in V$ on $I = X$ yields
   $$\operatorname{score}(W) \;\ge\; \sum_{j \in X} a_j - d_{\mathrm{root}}(X, i);$$
3. Consequently, whenever $d_{\mathrm{root}}(X, i) = 0$ (even if $d(X) = 1$ because $i \in (XA \setminus \{i\}) B$!), $K_i \subseteq \operatorname{span}(\text{chosen rows at } X \setminus \{i\})$ and `RowConstDet` holds at $i$ for **every** block size $r \ge 1$ and **every** `ONTO` invertible normalized solution.

**Proof.** Since $i \notin JA$, $X_I = XA \setminus \{i\}$ has $|X_I| = |XA| - 1$, while $Y_I = (XA \setminus \{i\}) B$ equals $(XAB) \setminus \{i\}$ if $i \notin (XA \setminus \{i\}) B$ and equals $XAB$ if $i \in (XA \setminus \{i\}) B$ (because $iB \setminus \{i\} \subseteq N_i B \subseteq (XA \setminus \{i\}) B$). Hence
$$d_{\mathrm{root}}(X, i) = m(|XA|-1) - (|XAB| - 1 + \mathbf{1}_{i \in Y_I}) - (m-1)(|X|-1) = d(X) - \mathbf{1}_{i \in Y_I}.$$
Because every chosen row at $j \in J$ and every vector in $K_i$ is supported on $X_I$ (vanishing at $i$!), the $k |J| r$ chosen rows at $J$ and all of $K_i$ lie in $L(X_I)$ (dimension $m |X_I| r - |Y_I| r$ under surjectivity on $X_I$). Direct dimension counting forces $d_{\mathrm{root}}(X, i) \ge 0$, and $d_{\mathrm{root}}(X, i) = 0$ makes the $k |J| r$ chosen rows at $J$ a basis of $L(X_I) \supseteq K_i$. Equivalently, in Theorem C's subspace functional, full $W$ achieves $\operatorname{score}(W) \ge \sum_{j \in X} a_j - d_{\mathrm{root}}(X, i)$ (Theorem 1.2 below), giving `RowConstDet` at all $r \ge 1$. $\blacksquare$

*Structural Impact:* Whenever $i \in (XA \setminus \{i\}) B$ (which happens generically on strongly connected dense digraphs!), Theorem A's original criterion $d(X) = 0$ is **structurally impossible** ($d(X) \ge 1$), yet Theorem A+ closes every $d(X) = 1$ rooted set in 3 lines.

#### Theorem 1.2 (Exact Hypergraph-Component Full-$W$ Formula)
For **any** reflexive compatible $(A, B)$, **any** root $i \in V$, and **any** subset $J \subseteq V \setminus \{i\}$ (rooted **or unrooted**!), let $I := J \cup \{i\}$, $X_I := N_i \cup JA$, $Y_I := X_I B$, and $d_{\mathrm{eff}}(i, J) := m |X_I| - |Y_I| - (m-1) |J|$. For each $z \in Y_I$, let $\mathcal{H}_z$ be the hypergraph on vertex set $H_z := \bigcup_{v \in X_I : z \in vB} F_v \subseteq I$ with hyperedges $\{F_v : v \in X_I,\; z \in vB\}$, and let $c_+(\mathcal{H}_z) \ge 1$ be the number of connected components of $\mathcal{H}_z$ (counting vertices in $H_z$ that only appear in size-1 fibers $F_v$ as isolated components). Then over **every** field $K$, the full zero-sum subspace tuple $U_v = W_v$ achieves **identically**:
$$\operatorname{score}(W) \;:=\; m \sum_{v \in V} \dim W_v - \sum_{z \in V} \dim\!\left(\sum_{v : z \in vB} W_v\right) \;=\; \sum_{j \in I} a_j \;-\; d_{\mathrm{eff}}(i, J) \;+\; \sum_{z \in Y_I} \bigl(c_+(\mathcal{H}_z) - 1\bigr).$$

**Proof.**
1. **Domain sum:** Each $v \in X_I$ has $\dim W_v = |F_v| - 1$, and $v \notin X_I$ has $\dim W_v = 0$. Counting incidences $(j, v)$ with $v \in X_j$ gives $\sum_{v \in X_I} |F_v| = |N_i| + \sum_{j \in J} (|N_j| + 1)$, so
   $$m \sum_{v \in V} \dim W_v = m \sum_{j \in I} |N_j| + m |J| - m |X_I|.$$
2. **Codomain sum:** For each $z \in Y_I$, $W_v = \{x \in K^I : \operatorname{supp}(x) \subseteq F_v,\ \sum x = 0\}$ is spanned by $\{e_a - e_b : a, b \in F_v\}$, i.e., the cut/difference space of the complete clique on $F_v$. Summing over $\{v \in X_I : z \in vB\}$ yields the incidence cycle/cut-orthogonal space of the hypergraph $\mathcal{H}_z$ on $H_z$, which is precisely $\{x \in K^{H_z} : \sum_{j \in C} x_j = 0 \text{ on each connected component } C \text{ of } \mathcal{H}_z\}$. Hence $\dim(\sum_{v: z \in vB} W_v) = |H_z| - c_+(\mathcal{H}_z)$.
3. **Output incidence count:** By $A \cap B^T = \Delta$ and $jB \setminus \{j\} \subseteq N_j B$, for every $j \in J$ we have $X_j B = (N_j \cup \{j\}) B = N_j B \sqcup \{j\}$, so $|X_j B| = |N_j B| + 1$, whereas $|X_i B| = |N_i B|$. Summing $|H_z|$ over $z \in Y_I$ counts pairs $(j, z)$ with $z \in X_j B$:
   $$\sum_{z \in Y_I} |H_z| = |N_i B| + \sum_{j \in J} (|N_j B| + 1) = \sum_{j \in I} |N_j B| + |J|.$$
4. **Subtraction:** Subtracting $\sum_{z \in Y_I} (|H_z| - c_+(\mathcal{H}_z))$ from $m \sum \dim W_v$ and adding/subtracting $|Y_I|$ gives
   $$\operatorname{score}(W) = \sum_{j \in I}(m|N_j| - |N_j B|) - \bigl(m|X_I| - |Y_I| - (m-1)|J|\bigr) + \sum_{z \in Y_I}\bigl(c_+(\mathcal{H}_z) - 1\bigr). \quad \blacksquare$$

*Why This Matters:* Theorem 1.2 reveals two completely new mechanisms beyond Theorem A: (i) **Theorem A+** (`d_eff = d_root = 0` when $d(X) = 1$), and (ii) **hypergraph component disconnectivity** ($c_+(\mathcal{H}_z) > 1$), which strictly lifts $\operatorname{score}(W)$ above $\sum a_j - d_{\mathrm{eff}}$ even when $d_{\mathrm{eff}} > 0$!

#### Theorem 1.3 (Exact 7-Vertex `L3 > L1` Single-Arc-Pruning Separation)
Does full $W$ (`L0 / L0+ / L1`) or vertex truncation (`L2`: $U_v \in \{0, W_v\}$) capture all of $\sigma_i(J)$ on strongly connected $C_3$-free compatible `3slot-ONTO` digraphs? **NO.** There exists an explicit 7-vertex strongly connected $C_3$-free reflexive compatible pair $(A, B)$ with $A \subseteq B \subseteq A^2$ satisfying local `3slot-ONTO` at all 7 vertices ($a = [1, 0, 0, 2, 1, 1, 1]$) at root $i = 6$ such that:
1. For **all $2^6 = 64$ subsets** $J \subseteq \{0, 1, 2, 3, 4, 5\}$, the full-$W$ score satisfies $\operatorname{score}(W; J) \le \sum_{j \in I} a_j - 1$ (maximum gap $-1$; all `L0`, `L0+`, and `L1` witnesses fail);
2. For **all $2^7 = 128$ vertex truncations** $U_v \in \{0, W_v\}$ on $I = \{0,\dots,6\}$, $\operatorname{score}(U) < 6$;
3. Yet pruning the **single incidence arc $2 \to 3$** inside fiber $F_3 = \{6, 2, 3\}$ — setting $U_3 := \operatorname{span}(e_6 - e_3) \subsetneq W_3$ and $U_v := W_v$ for $v \neq 3$ — drops domain dimension by $3 \cdot 1 = 3$ while disconnecting coordinate $2$ at **4 distinct outputs** $z$ ($-4$ codomain dimension, net gain $+1$), achieving over **every** field $K$:
   $$\operatorname{score}(U) \;=\; 3 \cdot 11 - 27 \;=\; 6 \;=\; \sum_{j=0}^6 a_j \quad \Longrightarrow \quad \text{all-size } (r \ge 1)\ \texttt{RowConstDet}\text{ at root } 6.$$

*Explicit Adjacency Witness (verified in `verify_cloud_closure.py` & `TheoremAPlusAndHierarchy.lean`):*
- Strict $A$ out-neighborhoods: $0 \to \{1,4\}$, $1 \to \{2\}$, $2 \to \{3,6\}$, $3 \to \{0,4\}$, $4 \to \{1,5\}$, $5 \to \{2,6\}$, $6 \to \{0,3\}$.
- Reflexive $B$ rows: $0 \to \{0,1,4\}$, $1 \to \{1,2,3\}$, $2 \to \{2,3,6\}$, $3 \to \{0,1,3,4,5\}$, $4 \to \{1,4,5\}$, $5 \to \{2,3,5,6\}$, $6 \to \{0,1,3,6\}$.

### 1.3 Full 6-Level Subspace Witness Hierarchy Census & `B = A^2` Rigidity

Across all Mission 1 sweeps (`mission1_ncrank.py`, `mission1_deep_ncrank.py`, `mission1_cpsat_and_anatomy.py`, `mission1_hierarchy_dissection.py`):

| Benchmark Sweep | Scope & Parameters | Key Classification Counts | Non-Coord (`L4`) | NC-Rank Gap (`L5`) |
|---|---|---|---:|---:|
| **Broad `3slot-ONTO` ($B = A^2$)** | `1,639` ONTO graphs ($n = 4..20$, incl. `1,628` with $H^1 = 0$, $C_4, C_5, C_4[T_2], \operatorname{Circ}_7, N_2..N_4$, 4-layer `SC12` DAGs, random non-layered) | `100%` of `a_i > 0` roots closed by `L0` tight rooted sets (`0` no-tight roots) | `0` | `0` |
| **Weighted / Chord-Enriched SC `B = A^2`** | `C_4[T_2]`, `C_5[T_2]`, `C_4[T_3,T_2,T_2,T_2]`, `200` SC arc-deletion mutants (`55` `a_i > 0` roots) | `55 / 55` closed by `L0` tight rooted sets (`0` beyond `L0`) | `0` | `0` |
| **CP-SAT Rigid SC `B = A^2` Hunt** | Direct search for SC $C_3$-free `3slot-ONTO` ($B = A^2$, $\max a_i > 0$) | Proved **UNSAT** for $n = 6, 7, 9$ (at $n = 8$, `C_4[T_2]` exists; at $n = 10$, 5s cap timed out — `C_5[T_2]` exists) | — | — |
| **General SC Compatible $(A, B)$ (`m = 3`, refined)** | `717` `a_i > 0` roots across random SC $A \subseteq B \subseteq A^2$, $n = 5..8$ | `L0`: `264`, `L0+` (Thm A+): `177`, `L1` ($c_+ > 1$): `250`, `L2`: `0`, `L3` (arc-pruning): `1` (`7v` witness!), `FAIL`: `25` | `0` | `0` |
| **General SC Compatible $(A, B)$ (`m = 3`, broad)** | `1,029` `a_i > 0` roots across `1,800` trials (`mission1_hierarchy.json`) | `L0`: `369`, `L1` (`L0+` & $c_+ > 1$): `597`, `FAIL`: `63` (e.g. $C_5$ with $B = A$, `a = [1,1,1,1,1]`) | `0` | `0` |
| **Direct NC-Rank Gap Hunt** | `360` random SC compatible $(A, B, J)$ pairs ($n = 5..7$, comparing $\operatorname{corank}(\mathcal{D}_1)$ vs. $\operatorname{corank}(\mathcal{D}_2)/2$) | `0 / 360` commutative-vs-noncommutative rank gaps | `0` | `0` |

**Diagnosis for Mission 1:**
1. Every genuinely tight witness discovered across all sweeps is **combinatorial** (a **partition-refinement / arc-pruning subspace** $U_v \le W_v$ induced by a sub-relation of incidences at each $v$, with **zero** genuinely non-coordinate subspaces and **zero** commutative-vs-nc rank gaps).
2. In the general compatible regime $A \subseteq B \subsetneq A^2$, `FAIL` roots exist (consistent with the tight-set obstruction when every $a_j > 0$, e.g., $C_5$ with $B = A$). Notably, **zero** graphs had *all* roots fail whenever at least one $a_j = 0$, and **100%** of strongly connected `B = A^2` `3slot-ONTO` hosts we found were closed already at `L0`.
3. For a general proof of `QSlotConstDetHyp 3` via Theorem C, **arc-pruning (partition refinement)** of the full-$W$ incidence hypergraph — NOT just subset choice $J$ — is provably required in general compatible pairs (Theorem 1.3), and the exact hypergraph-component score formula (Theorem 1.2) provides the clean combinatorial objective for optimizing sub-relations!

---

## Mission 2 — Cracking the Minimax Gap of Fractional Adaptive-$B$ (Eq. (12), Statement `(M)`)

### 2.1 Executive Verdict & Exhaustive Sweep Coverage
Recall for a reflexive $C_3$-free digraph $A$, positive weights $w \in \mathbb{R}_{>0}^V$, $S = \{(i, j) : j \in S_i\}$, and $\Gamma_{ik} = \{(i, j) : j \in S_i, j \to k\} \cup \{(j, k) : j \in N_i, k \in S_j\}$:
$$\operatorname{payoff}_i(z; w) := w(N_i) - w(S_i) + \sum_{j \in S_i} w_j z_{ij} - \sum_{k \in T_i} w_k \max_{e \in \Gamma_{ik}} z_e, \qquad \mu(A, w) := \max_{z \in [0, 1]^S} \min_{i \in V} \operatorname{payoff}_i(z; w).$$
By total unimodularity of the bipartite max-weight-closure constraints $z_e - y_{ik} \le 0$ (or equivalently finite level-set Choquet integration, formalized in `AdaptiveBBridge.lean`), Statement `(M)` ($\mu(A, w) \le 0$) is **equivalent** to the existence of a single $p \in \Delta(V)$ satisfying $\max_{Z \in \{0,1\}^S} p^T \operatorname{payoff}(Z; w) \le 0$, and **immediately implies full unrestricted Weighted `SNC_3` and `CH(3)`** via $z \equiv 1/2$.

| Sweep / Red-Team Campaign | Scope | Statement `(M)` Violations | Single-Arc `(M_arc)` Violations | `(M_single)` Violations |
|---|---|---:|---:|---:|
| **Coordinator Broad Sweep** (`mission2_adaptive_b.py`) | `2,528+` $C_3$-free graphs ($n = 4..19$, circulants, $N_2..N_6$, $C_{3d+4}$, blowups, 4-layer dense, random SC) | **`0`** | — | Found |
| **Exhaustive $n = 4, 5, 6$** (`mission2_deep_hunter.py` + `m2_red_phase1`) | All `1` ($n=4$), all `9` ($n=5$ non-iso / all `774` labeled), and all `75` non-iso SC ($n=6$) over **all** $w \in \mathbb{R}_{>0}^n$ | **`0`** | **`0`** | **Exact 1/75 (`G6_bip`)** |
| **Zero-Bilinearity Joint-Graph CP-SAT** (`m2_red_phase3`) | Simultaneous search over ALL $C_3$-free graphs + fractional $z \in \{0, 1/K, \dots, 1\}^S$ | **PROVED `INFEASIBLE`** ($n=6$: 5 weight profiles; $n=7$: 3 profiles; $n=8$: geom); `0` hits $n=9$ | — | Unweighted `n ≤ 8` **PROVED `INFEASIBLE`** |
| **Non-Abelian Cayley & Extremal Families** (`m2_red_phase4/5`) | `15` non-Abelian groups ($D_5..D_{10}$, $\mathrm{Dic}_2..\mathrm{Dic}_4$, $A_4$, $S_4$, $\mathrm{SL}_2(\mathbb{F}_3)$, semidirect products; `412` maximal $C_3$-free gen. sets), `G14_2orb`, `Ring4(C_8(1,3))` ($n=28$), Paley $K_{7,7}/K_{11,11}$, tori, $G_6$ blowups ($n=9..36$) | **`0`** | **`0`** | Many (incl. `N_3`, `G14_2orb`, `Paley K_{7,7}`, `n=12,15` unw.) |
| **Evolutionary + Unbounded-Weight Farkas $\eta(z)$** (`m2_red_phase2`) | `80` $M_3$-tight 1–3 arc mutants + `329` evolutionary graph-space elites ($n = 7..14$, capturing weight ratios up to $1 : 10^{50}$) | **`0`** | **`0`** | Found |
| **Dedicated `(M_arc)` / Support-2 Hill-Climbs** (`M2-BLUE` + `M2-RED`) | `4,000+` adversarial weight hill-climbs + `269` weighted hard instances across `G6_bip`, `Bip_K44`, `Bip_K55`, `N_2`, `N_3`, `Circ13..19`, random SC | **`0`** | **`0`** | Many |
| **Generalized $q = 4$ Crucible** (`m2_red_phase7`) | `14` girth-$\ge 5$ digraphs (incl. oriented Heawood $n=14$, $C_{13}(1,2,3)$, $C_{17}(1,2,3,4)$, blowups), `25` extreme weights each | **`0`** | — | — |
| **Universal Coupled CFZ (Arbitrary Reflexive $A$)** (`M2-BLUE`) | **`6,600+`** arbitrary reflexive $A$ (with $C_3$'s, digons, tournaments, `Paley_7/11`, `obs6`, `obs6^op`) | **`0`** (`0/6,600+`) | (`obs6^op` needs `|supp|=4`!) | — |

**Key Quantitative Observation (Real Fractional-Over-Binary Gap!):**
Even though `(M)` always hits the ceiling $\le 0$, optimal fractional $z^*$ strictly beats **every** binary $Z \in \{0, 1\}^S$ (and even $z \equiv 1/2$) by huge margins:
- `G6_bip` ($w = [3,3,3,1,1,1]/12$): $\mu_{\mathrm{bin}} = -1/6 = -0.1667 < \mu_{1/2} = -1/8 = -0.1250 < \mu_{\mathrm{frac}} = -11/108 \approx -0.1019$ (achieved at $z^* \equiv 5/9$, gap $+0.0648$);
- `N_3 = C_{11}(1,2,4)` (at `(M_single)`-violating weights): $\mu_{\mathrm{bin}} = -0.9141 < \mu_{1/2} = -0.4670 < \mu_{\mathrm{frac}} = -0.4600$ (gap **$+0.4541$** over every binary $Z$!).

### 2.2 New Theorems & Exact Rational Separations Proved in Mission 2

#### Theorem 2.1 (Complete Refutation of `(M_single)` — Minimal Weighted, Unweighted, & Vertex-Transitive Witnesses)
The single-vertex (Dirac delta $p = e_i$) strengthening `(M_single)` — *"there exists $i \in V$ such that $\max_{U \subseteq S_i} (w(N_i) - w(S_i \setminus U) - w(U A \cap T_i)) \le 0$"* — is **FALSE**, both weighted and unweighted, bipartite and non-bipartite, and even on vertex-transitive circulants:
- **Exact small-$n$ classification (over all $w \in \mathbb{R}_{>0}^n$):** `0 / 1` at $n = 4$, `0 / 9` at $n = 5$, and **uniquely `1 / 75`** among all non-isomorphic strongly connected $C_3$-free digraphs at $n = 6$: **`G6_bip`** (oriented $K_{3,3}$).
- **Exact unweighted threshold:** Joint-Graph CP-SAT proved **no** unweighted $C_3$-free counterexample exists for $n \le 8$; explicit unweighted counterexamples exist at $n = 12$ (bipartite) and $n = 15$ (non-bipartite).

| # | Exact Witness | $n$ | Class | Integer Weights $w$ | Exact `single_max(i)` | Exact Single-Arc Dual Certifying `(M)` |
|---|---|---|---|---|---|---|
| 1 | **`G6_bip`** ($h \to 3+h, 3+(h+1)$; $3+(h+2) \to h$) | **6** *(exact min)* | SC Bipartite | `[3,3,3,1,1,1]` | `[+1,+1,+1,+1,+1,+1]` | Arc `3 → 1`, $p_1 = 4/9, p_3 = 5/9 \implies \mu = \mathbf{-11/108}$ (tight!) |
| 2 | **`G6_bip[I_3,I_3,I_3,1,1,1]`** ($K_{9,3}$) | **12** | SC Bipartite, **Unweighted** | `[1]*12` | `+1` at all 12v | Arc `9 → 3` certifies $\mu = -11/108 < 0$ |
| 3 | **`G6_bip[C_4,C_4,C_4,1,1,1]`** | **15** | SC **Non-Bip, Unweighted** | `[1]*15` | $\ge +1$ at all 15v | Single arc certifies $\mu \le -0.11282 < 0$ |
| 4 | **`G6_bip[T_2,1,1,1,1,1]`** | **7** *(min non-bip)* | SC **Non-Bip** | `[2,3,5,3,1,1,1]` | `[+1]*7` | Arc `5 → 3` certifies $\mu = -0.20221 < 0$ |
| 5 | **`N_3 = C_{11}(1,2,4)`** | **11** | **Vertex-Transitive Non-Bip** | `[4,1,7,13,8,1,1,1,24,12,1]` (and M2-BLUE `sum=1004` giving `+17/1004`) | `[1,6,4,1,11,1,1,29,3,1,1]` | Arc `10 → 3`, $p_3 = p_{10} = 1/2$ with integer flow certifies **`payoff_3 + payoff_{10} ≤ -17`** ($\mu \le \mathbf{-17/146}$) |

#### Theorem 2.2 (Universal No-Go for Fiberwise Projected Level-Expanded Lifts into CFZ `k = 1`)
Let $A = C_4$ on $\mathbb{Z}_4$ ($A(i, j) \iff j \in \{i, i+1\}$), and fix **any** strictly interior fractional vector $z \in (0, 1)^{\mathbb{Z}_4}$ (in particular $z \equiv 1/2$). Let $L$ be any nonempty finite set of layers, let $(\widetilde{A}, \widetilde{B})$ be any reflexive relations on $\mathbb{Z}_4 \times L$ that are **fiberwise projected** ($\widetilde{A}((i,\ell),(j,\ell')) \implies A(i,j)$ and $\widetilde{B}((i,\ell),(j,\ell')) \implies A^2(i,j)$), and let $\alpha : \mathbb{Z}_4 \times L \to \mathbb{R}_{\ge 0}$ define lifted weights $W(j,\ell') := \alpha(j,\ell') w_j$. Then it is **impossible** that for every $u = (i, \ell) \in \mathbb{Z}_4 \times L$ there exists $\gamma_u > 0$ such that
$$\forall w \in \mathbb{R}_{\ge 0}^{\mathbb{Z}_4},\qquad \operatorname{CFZ}_u(\widetilde{A}, \widetilde{B}; W) \;\ge\; \gamma_u \cdot \operatorname{payoff}_i(z; w).$$
*(Note: this holds even without assuming $\widetilde{A} \cap \widetilde{B}^T = \Delta$! Furthermore, CP-SAT proved `INFEASIBLE` even for **unprojected** compatible lifts on $C_4 \times \{0,1\}$ and $C_5 \times \{0,1\}$.)*

**Complete 6-Line Proof (Formalized in `AdaptiveBNoGoAndUncrossing.lean`).** For each $u \in \mathbb{Z}_4 \times L$, set $P(u) := \{v \in F_{u.1+1} : \widetilde{A}(u,v) \land \widetilde{B}(u,v) \land \alpha(v) > 0\}$ and $W(S) := \sum_{v \in S} \alpha(v)$, where $F_j := \{j\} \times L$ and $\widetilde{C} := \widetilde{A}\widetilde{B} \cup \widetilde{B}\widetilde{A}$.
1. Evaluating at $w = e_{i+1}$ (using $\widetilde{A} \cup \widetilde{B} \subseteq \widetilde{C}$ by reflexivity) gives $0 < \gamma_u \le \operatorname{CFZ}_u(\widetilde{A},\widetilde{B}; e_{i+1}) \le W(P(u))$.
2. Evaluating at $w = e_{i+2}$ (where $\widetilde{A}$ has no arcs $F_i \to F_{i+2}$) gives $W(\{v \in F_{i+2} : \widetilde{C}(u,v) \land \neg\widetilde{B}(u,v) \land \alpha(v) > 0\}) \le (1 - z_i)\gamma_u \le (1 - z_i) W(P(u))$.
3. Evaluating at $w = e_{i+3}$ (where neither $\widetilde{A}$ nor $\widetilde{B}$ has arcs $F_i \to F_{i+3}$) gives $W(\{v \in F_{i+3} : \widetilde{C}(u,v) \land \alpha(v) > 0\}) \le \max(z_i, z_{i+1}) \gamma_u \le \max(z_i, z_{i+1}) W(P(u))$.
4. Pick $u_* \in \mathbb{Z}_4 \times L$ minimizing $W(P(u))$ with minimum value $m_* := W(P(u_*)) > 0$, and pick $x \in P(u_*)$.
5. Every $y \in P(x)$ satisfies $\widetilde{A}(u_*, x) \land \widetilde{B}(x, y) \implies \widetilde{C}(u_*, y)$, so $W(P(x) \setminus \widetilde{B}(u_*)) \le (1 - z_i) m_* < m_* \le W(P(x))$; hence $\exists y \in P(x) \cap \widetilde{B}(u_*)$.
6. Every $t \in P(y)$ satisfies $\widetilde{B}(u_*, y) \land \widetilde{A}(y, t) \implies \widetilde{C}(u_*, t)$, giving $m_* \le W(P(y)) \le \max(z_i, z_{i+1}) m_* < m_*$, contradiction! $\blacksquare$

#### Theorem 2.3 (Exact Support-Coupling Law & Four Structural Separations)
1. **Support-Coupling Law (Formalized in `AdaptiveBNoGoAndUncrossing.lean`):** If $p \in \Delta(V)$ has support $\operatorname{supp}(p)$ that is an **independent set** in $A$, then Type-2 arcs $(j, k) \in \Gamma_{ik}$ ($j \in N_i$) never touch $\operatorname{supp}(p)$, so rows in $\operatorname{supp}(p)$ completely decouple:
   $$\max_{z \in [0,1]^S} \sum_{i \in V} p_i \operatorname{payoff}_i(z; w) \;=\; \sum_{i \in \operatorname{supp}(p)} p_i \, \operatorname{singleMax}_i(w) \;\ge\; \min_{i \in V} \operatorname{singleMax}_i(w).$$
   Hence on any `(M_single)` violator (`G6_bip`, `N_3`, etc.), **every** valid dual separator $p \in \Delta(V)$ MUST contain a directed arc $u \to v$ of $A$ in $\operatorname{supp}(p)$!
2. **Exact `G_9` No-Universal-$p^*$ & Type-2-Only Failures:** On the 9-vertex strongly connected $C_3$-free digraph $G_9$, the disjoint nonnegative weights $w_1 = [1,0,1,0,0,1,0,0,0]/14$ and $w_2 = [0,4,0,0,4,0,0,0,3]/14$ satisfy $(w_1(N_i) - w_1(S_i)) + (w_2(N_i) - w_2(T_i)) \ge +1/14 > 0$ at **every** vertex $i \in \{0,\dots,8\}$. Thus **no** weight-independent probability vector $p^*(A) \in \Delta(V)$ can certify even $\{z \equiv 0, z \equiv 1\}$! Perturbing zeros to $1/1409$ gives strictly positive $w > 0$ and binary $z$ with **Type-2-only** (`AB` without `BA`) payoff $\ge +98/1409 > 0$ at every row! Similarly, every fixed convex split $\alpha\,\text{Type-1} + (1-\alpha)\,\text{Type-2}$ (e.g. $\alpha = 1/2$ on $G_9$) and every standard measure ($p = w$, stationary $A$, stationary $A^T$, `SNC` dual, `M_3` dual, BCCT $q=2$ minimizer) fails.
3. **Surprise Discovery — Single-Arc Duality `(M_arc)`:** Despite all of the above failures, **single-arc dual separators** $p = \alpha e_u + (1 - \alpha) e_v$ ($u \to v \in A$) survived **100%** of all `4,000+` adversarial weight hill-climbs and `269+` hard instances (`0` violations!), and even achieved the exact global optimum on `G6_bip` (`-11/108`) and closed `N_3` (`≤ -17/146`).

#### Theorem 2.4 (Submodular Uncrossing, Independent-Blowup Reduction, & Universal Coupled CFZ Conjecture)
Let $A$ be **any** finite reflexive relation on $V$ (digons and $C_3$'s allowed!), $\mathcal{B}(A) := \{B : \Delta \subseteq B,\; A \cap B^T = \Delta\}$, $E_{\mathrm{compat}}(A) := \{(i, j) : i \neq j,\; \neg A(j, i)\}$, and $\operatorname{CFZ}_i(A, B; w) := w(A^\circ(i)) + w(B^\circ(i)) - w((AB \cup BA)^\circ(i))$.
1. **Submodular Uncrossing (Formalized in `AdaptiveBNoGoAndUncrossing.lean`):** $\mathcal{B}(A)$ is closed under $\cap$ and $\cup$, and for every $w \ge 0$, $i \in V$, and $B_0, B_1 \in \mathcal{B}(A)$:
   $$\operatorname{CFZ}_i(A, B_0; w) + \operatorname{CFZ}_i(A, B_1; w) \;\le\; \operatorname{CFZ}_i(A, B_0 \cap B_1; w) + \operatorname{CFZ}_i(A, B_0 \cup B_1; w).$$
   *Proof:* $w(A^\circ(i))$ cancels, $w(B_0^\circ(i)) + w(B_1^\circ(i)) = w((B_0 \cap B_1)^\circ(i)) + w((B_0 \cup B_1)^\circ(i))$, while $C(B_0 \cup B_1) = C(B_0) \cup C(B_1)$ and $C(B_0 \cap B_1) \subseteq C(B_0) \cap C(B_1)$ give $w(C(B_0 \cap B_1)) + w(C(B_0 \cup B_1)) \le w(C(B_0)) + w(C(B_1))$. $\blacksquare$
2. **Exact Cancellation & Jensen Chain Dominance:** Defining $\operatorname{UnivCFZ}_i(A, z; w) := \sum_{(i,j) \in E_{\mathrm{compat}}} w_j z_{ij} - \sum_{k \notin A(i)} w_k \max_{e \in \Gamma^A_{ik}} z_e$, binary $z_B$ reproduces $\operatorname{CFZ}_i(A, B; w)$ identically (exact cancellation of $w(A(i))$ and $w_i$), and any convex mixture $\mu$ over $\mathcal{B}(A)$ with marginals $z_\mu$ satisfies $\sum_B \mu(B) \operatorname{CFZ}_i(A, B; w) \le \operatorname{UnivCFZ}_i(A, z_\mu; w)$ (equality on nested chains). Restricting $z$ on $C_3$-free $A$ to $1$ on $A^\circ$, $z \in [0,1]^S$ on $S$, $0$ outside $A^2$ recovers Eq. (12) identically — so **Universal Coupled CFZ $\implies$ Statement `(M)` $\implies$ Weighted `SNC_3` & `CH(3)`**!
3. **Independent-Set Blowup Reduction (Formalized in `AdaptiveBNoGoAndUncrossing.lean`):** For positive integer weights $m : V \to \mathbb{N}_{>0}$, the independent-set blowup $A[I_{m_1}, \dots, I_{m_n}]$ preserves reflexivity, $C_3$-freeness, and satisfies $\operatorname{UnivCFZ}_{(i,a)}(A', z'; \mathbf{1}) = \operatorname{UnivCFZ}_i(A, z; m)$ identically; by density of $\mathbb{Q}_{>0}$ and linearity in $w$, **unweighted Universal Coupled CFZ (resp. unweighted `(M)`) $\iff$ real-weighted Universal Coupled CFZ (resp. real-weighted `(M)`)**!
4. **Empirical Survival & Sharpness:** Universal Coupled CFZ survived **`0 / 6,600+`** attacks across arbitrary reflexive $A$ (with $C_3$'s, digons, tournaments, `Paley_7/11`, `obs6^op` where minimum dual support reaches `4`). Both structural hypotheses are **sharp**:
   - Dropping `BA` (`AB`-only) fails on 6-vertex tournament `obs6` with a single binary $B \subseteq \mathrm{obs}_6$ and $w = [10,6,5,3,3,9]/36$ ($\min_i = +1/36 > 0$);
   - Mixing two *different* base relations $(A_0, B_0)$ and $(A_1, B_1)$ fails at $n = 4$ even at **unit weights** $w = (1,1,1,1)$ ($(M_0 + M_1)\mathbf{1} = [1, 1, 1, 5] \ge +1$).
   - *Symplectic Diagnosis:* Lifting CFZ's symplectic proof ($P Q = Q P$ on $M_r(A) \oplus M_r(B)$) directly to two coupled compatible relations $(A, B_0), (A, B_1)$ fails precisely because the cross-copy companion $Y_{0,1}$ is missing from the decoupled equation $P Q_{0,0} = Q_0 P_0$; resolving that cross-copy coupling is the exact algebraic frontier for proving Universal Coupled CFZ!

---

## Mission 3 — Beating the 6-Vertex §7 Obstruction & Generalized Two-Relation Residual Charging

### 3.1 Exact Autopsy of the 6-Vertex §7 Obstruction (`Obs6`)
On `Obs6` (reflexive rows `012, 123, 234, 34, 45, 015`, a $C_4$-blowup $\{0,1\} \to \{2,3\} \to \{4\} \to \{5\} \to \{0,1\}$):
- Unique global minimizer $H = A + (0, 3)$ is maximal $HHA$-free yet retains **4 unoriented blocked pairs** $\{0,4\}, \{1,4\}, \{2,5\}, \{3,5\}$, breaking BCCT's tournament base case.
- For every $\gamma > 0$ in $p_\gamma = \gamma b_1 + b_2$, $\Phi_\gamma(R) - \Phi_\gamma(H) = +\gamma > 0$; the reverse-symmetric objective $\Phi(H) + \Phi^{\mathrm{rev}}(H^T)$ also fails ($50 < 52$).
- Unconditionally (for **every** $HHA$-free $H \supseteq A$), **$(RA) \cap (RA^2)^T = \Delta$**, which eliminates all cross-collisions except exactly three maximal base-case defect classes: `2b-i` (blocked witness $y \to_H w \to_A u$, loss $+1$; sole defect on `Obs6`), `2b-ii` (alternating 4-cycle $v \to_H y \to_A w \to_H u \to_A v$, loss up to $+2$), and `mut-d2` (mutual distance-2 collision, loss $+1$).

### 3.2 New Unconditional Positive Theorem: Asymmetric Two-Relation Real-Weighted BCCT

#### Theorem 3.1 (Theorem M3-Blue-1 — Unconditional Asymmetric Two-Relation Real-Weighted BCCT, Formalized in `AsymTwoRelBCCT.lean`)
Let $V$ be finite, let $A_1, A_2$ be reflexive relations on $V$ with $A_1 \cap A_2^T = \Delta$, let $S_1 \subseteq A_1$ and $S_2 \subseteq A_2$ be reflexive step relations satisfying the **exact sharp one-sided inclusion**
$$S_1 \subseteq A_2 \;\lor\; S_2 \subseteq A_1,$$
and let $w : V \to \mathbb{R}_{\ge 0}$ be any nonnegative real vertex weight. For $(H_1, H_2) \in \operatorname{Ext}(A_1, A_2) := \{(H_1, H_2) : A_1 \subseteq H_1, A_2 \subseteq H_2, H_1 \cap H_2^T = \Delta\}$, define left-Galois residuals $R_1 := S_1 \backslash H_1$, $R_2 := S_2 \backslash H_2$ and cross-step pair energy $\Phi_w(F_1, F_2) := \sum_{v \in V} w(v)(b_{S_2}(v F_1) + b_{S_1}(v F_2))$. Then:
1. **Rootedness:** $v \in v R_1 \land v \notin (v R_1 \setminus \{v\}) A_2$, and $v \in v R_2 \land v \notin (v R_2 \setminus \{v\}) A_1$.
2. **Residual Inequality:** For every locally saturated $(H_1, H_2) \in \operatorname{Ext}(A_1, A_2)$ (in particular every lexicographic $(\Phi_w, \Psi_w)$-minimizer, which handles $w(v) = 0$ cleanly),
   $$\Phi_w(R_1, R_2) \;\le\; \Phi_w(H_1, H_2).$$
   *(Proof innovation: decoupled asymmetric induction updating ONLY $H_1 \to H_1'$ on $U = \{u \neq z : \neg H_1(u, z) \land \neg H_2(z, u)\}$ while holding $H_2$ fixed eliminates cross-row conflicts, combined with an 8-line **Archimedean floor/ceiling Hall transport** using $w_N^- = \lfloor N w \rfloor$, $w_N^+ = \lceil N w \rceil$ and letting $N \to \infty$ — requiring **ZERO compactness and ZERO topology**!)*
3. **All-`(p, q, k)` Unconditional Endomorphism Corollary:** For every reflexive $A$ with $A^p \cap (A^q)^T = \Delta$ ($p, q \ge 1$) and $1 \le k \le \min(p, q)$, $(H_1, H_2) \mapsto (R_1 A^k, R_2 A^k)$ is an **unconditional endomorphism** of $\operatorname{Ext}(A^p, A^q)$, and at every lexicographic minimizer:
   $$\sum_{v \in V} w(v)\bigl(b_k(v R_1) + b_k(v R_2)\bigr) \;\le\; \sum_{v \in V} w(v)\bigl(b_k((v R_1) A^k) + b_k((v R_2) A^k)\bigr),$$
   recovering real-weighted $q = 2$ BCCT at $(1,1,1)$ and yielding the unconditional $C_3$-free $(A, A^2)$ theorem at $(1,2,1)$.
4. **Sharpness — Exact `n = 3` Separation from Weighted CFZ `k = 1`:** Dropping $(S_1 \subseteq A_2 \lor S_2 \subseteq A_1)$ breaks Theorem 3.1 already at $n = 3$:
   - **All global minimizers fail:** $A' = \{(0,1),(0,2),(1,0)\} \cup \Delta$, $B' = \{(1,2),(2,1)\} \cup \Delta$, $w = (3,4,5) \implies \Phi_w(H_1, H_2) = 79 < 94 = \Phi_w(R_1, R_2)$ at every global minimizer.
   - **Oriented-DAG maximal failure (formalized in `AsymTwoRelBCCT.lean`):** $A' = \{2 \to 0\} \cup \Delta$, $B' = \{2 \to 1\} \cup \Delta$, $w = (2,5,5)$, maximal $(H_1, H_2) \implies \Phi_w(H_1, H_2) = 45 < 55 = \Phi_w(R_1, R_2)$.

### 3.3 Exact $q = 3$ Telescoping Sign-Inversion & Complete Refutation of Relaxations (`CE1–CE6c`)

#### Theorem 3.2 (Exact $q = 3$ Telescoping Rigidity & Sign-Inversion No-Go, Formalized in `AsymTwoRelBCCT.lean`)
For every girth-$>3$ reflexive $A$, every $H \in \operatorname{Ext}_{HHA}(A)$ with $R = A \backslash H$, and every $w \ge 0$, letting $p(X) = b_1(X) + b_2(X)$ and $\Phi_w(F) = \sum_v w_v p(v F)$:
1. $RA \in \operatorname{Ext}_{HHA}(A)$ and $(RA) \cap (RA^2)^T = \Delta$ unconditionally;
2. **Exact Telescoping Identity:**
   $$\Phi_w(R) - \Phi_w(H) \;=\; \bigl(\Phi_w(RA) - \Phi_w(H)\bigr) \;+\; \sum_{v \in V} w_v \, f_3(v R; w);$$
3. **Sign-Inversion No-Go:** On any `[Nontrivial V]` with $w > 0$ and $f_3(X; w) > 0$ on all proper nonempty $X \subsetneq V$, automatically $v R \neq V$ for every $H \in \operatorname{Ext}_{HHA}(A)$, and **every global $\Phi_w$-minimizer $H$ satisfies strictly $\Phi_w(H) < \Phi_w(R)$**!

*Why This Kills the `f_3`-Conditioned Mirage:* On `Obs6`, $R(H) A = H$ identically and $f_3(\{1\}) + f_3(\{3\}) + f_3(\{4\}) + f_3(\{5\}) \equiv 0$, which algebraically disguises $+\sum w_v f_3(vR)$ as $-\sum c_{v,j} w_v f_3(\{j\})$ ($c_{v,j} \in \{0, 1/3, 2/3\}$). Across `124/124` strongly connected $f_3$-feasible hosts and `5,316` random checks, `H-Cond` ($\Phi_w(R) \le \Phi_w(H)$ at global minimizers under all-set $f_3 \ge 0$) held solely because **Weighted `SNC_3` already holds on those hosts** — `H-Cond` is logically equivalent to the non-existence of strict $f_3 > 0$ counterexamples, not an independent proof path!

#### Complete Refutation Table of Every Single- and Two-Relation $q = 3$ Relaxation (`CE1–CE6c`)

| ID | Relaxation Killed | Minimal Witness | Weights $w$ | Exact Energy Gap |
|---|---|---|---|---|
| **CE1** | Singleton $M_3 w \ge 0$ only (weighted) | $n = 5$: $C_4 + \text{universal sink } 4$ | `(1, 1, 2, 2, 1)` | Unique $H=A$: $\Phi_w(H) = 25 < 26 = \Phi_w(R)$ (`+1`) |
| **CE2** | Singleton $M_3 \mathbf{1} \ge 0$ only (**unweighted**) | $n = 7$: $\text{Obs6} + \text{universal sink } 6$ *(CP-SAT min!)* | `(1, 1, 1, 1, 1, 1, 1)` | Unique min $H=A+03$: $\Phi_1(H) = 25 < 26 = \Phi_1(R)$ (`+1`) |
| **CE3a** | Maximal/saturated $H$ under **full all-set $f_3 \ge 0$** (weighted) | $n = 4$: directed path $P_4$, $H = C_4$ | `(1, 2, 2, 1)` | $\Phi_w(H) = 15 < 19 = \Phi_w(R)$ (`+4`) |
| **CE3b** | Maximal/saturated $H$ under **full all-set $f_3 \ge 0$** (**unweighted**) | $n = 7$ DAG (`rand_n7_111`), $H = A + \{06, 51\}$ | `[1]*7` | $\Phi_1(H) = 18 < 23 = \Phi_1(R)$ (`+5`) |
| **CE4** | `H-TwoRel-Gap` Regime II, **`OpA` AND `OpB` simultaneously** | $n = 5$ SC: $C_5$ | `(1, 3, 1, 4, 2)` | Unique min $\Psi = 41 < 42$ for **both** `OpA` & `OpB` (`+1`) |
| **CE5** | `H-TwoRel-Gap` Regime II, **`OpC`** | $n = 5$ SC: $C_5$ | `(3, 11, 2, 1, 1)` & `(4, 15, 3, 1, 1)` | Unique min $53 < 54$ (`+1`) & $76 < 92$ (`+16`) |
| **CE6a** | `H-TwoRel-Gap` Regime I, **`OpA`** (**unweighted**) | $n = 6$ SC digraph | `[1]*6` | **All 6** global mins: $14 < 15$ (`+1`) |
| **CE6b** | `H-TwoRel-Gap` Regime I, **`OpC`** (**unweighted**) | $n = 5$ SC: $C_5$ | `[1]*5` | Unique min: $5 < 10$ (`+5`) |
| **CE6c** | `H-TwoRel-Gap` Regime I, **`OpB`** (**unweighted**) | $n = 6$ SC: $C_6$ | `[1]*6` | Unique min $(H_1^*, A^2)$ has 2-cycle $0 \leftrightarrow 3$ & $R_2 = H_1^* \backslash A^2 = \emptyset$ (non-reflexive degeneracy!) |

---

## Mission 4 — Kernel-Verified Lean 4.35.0 Formalization & Zero-Float Computational Certification

### 4.1 Lean 4.35.0 Verification Summary (`cloud_ch_closure/lean/`)
Every module below is 100% self-contained (pure Mathlib imports only, zero `DATG/` modifications), compiled individually under
```bash
lake env lean -Dweak.linter.mathlibStandardSet=true -Dweak.linter.style.whitespace=true -DautoImplicit=false <file>
```
with **exit code `0`, `0` errors, `0` warnings, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom axioms**, and every public theorem audited via `#guard_msgs in #print axioms` strictly within `{propext, Classical.choice, Quot.sound}`:

| Module | Lines | Public Theorems | Core Formalized Results | Status |
|---|---:|---:|---|---|
| `WeightedBCCT.lean` | `2,417` | `20` | Full Theorem A (4-line linear-algebra tight-rooted-set closure over any field $K$), Full Theorem B (real-weighted BCCT $\Phi(R) \le \Phi(H)$ via tournament base + Hall transport + submodularity), real-weighted `SNC`, non-symplectic 2-slot closure | **VERIFIED** |
| `NcRankPencil.lean` | `1,920` | `24` | Full Theorem C: graph-defined linear pencil $\mathcal{D}_r$, subspace shrinkage $\sigma_i(J) \ge \sum a_j \implies \dim \ker \mathcal{D}_r \ge r \sum a_j$, exact `ONTO` equivalence & all-size ($r \ge 1$) `RowConstDet`, Theorem A embedding, in-kernel $C_4$ calibrations | **VERIFIED** |
| `AdaptiveBBridge.lean` | `1,263` | `13` | Full Eq. (12) Bridge: strict shells & $|\Gamma_{ik}| \ge 2$, concavity of $\operatorname{payoff}_i(z)$, exact $z \equiv 1/2$ identity, binary CFZ equivalence, finite Choquet/level-set integration, exact minimax equivalence, dual flow certification, `Statement (M) => Weighted SNC_3 & CH(3)` | **VERIFIED** |
| `AsymTwoRelBCCT.lean` | `1,854` | `21` | Theorem M3-Blue-1 (real-weighted asymmetric two-relation BCCT via zero-compactness Archimedean Hall transport), All-`(p, q, k)` endomorphism & weighted BCCT corollary, exact sharp `n = 3` CFZ `k = 1` counterexample (`45 < 55`), unconditional $(RA) \cap (RA^2)^T = \Delta$, exact $q = 3$ telescoping identity & strict sign-inversion no-go | **VERIFIED** |
| `TheoremAPlusAndHierarchy.lean` | `3,049` | `36` | Theorem A+ (`d_root ≥ 0` & all-size direct `RowConstDet`), Exact Hypergraph-Component Full-$W$ Formula over any field $K$, and in-kernel 7-vertex `L3 > L1` arc-pruning separation over every field $K$ | **VERIFIED** |
| `AdaptiveBNoGoAndUncrossing.lean` | `2,091` | `22` | Universal Fiberwise Lift No-Go on $C_4$, Submodular Uncrossing & Universal Coupled CFZ hierarchy, Independent-Set Blowup Reduction (unweighted $\implies$ real-weighted), Support-Coupling Law, and exact in-kernel `N_3` & `G_9` separations | **VERIFIED** |
| **TOTAL** | **`12,594`** | **`136`** | **6 standalone pure-Mathlib Lean 4.35.0 modules (0 errors, 0 warnings, 0 `sorry`, 0 `native_decide`)** | **ALL 6 VERIFIED** |

*(See `cloud_ch_closure/lean/MANIFEST.md` for full per-theorem axiom audit logs.)*

### 4.2 Pure-Stdlib Exact-Arithmetic Zero-Float Certification (`tools/audit_zero_float.py`)
All four standalone exact verifiers passed `python3 -u -B -W error tools/audit_zero_float.py` with **0 floats, 0 `/`, 0 third-party imports, 0 warnings, 0 `__pycache__`, exit 0**:

| Verifier Script | AST Nodes | Scope Certified | Audit Status |
|---|---:|---|---|
| `cloud_ch_closure/scripts/verify_cloud_closure.py` | `15,303` | Unified master verifier across ALL 3 research missions (M1 calibrations + Thm A+ + exhaustive 64/128 7v `L3 > L1`; M2 all 5 `(M_single)` refutations + single-arc duals + `G_9` + `obs6` + `Diff-A`; M3 `Obs6` + M3-Blue-1 + All-`(p,q,k)` + `n=3` sep + `CE1–CE6c`) | **AST PASS / RUN PASS** |
| `cloud_ch_closure/scripts/m2_red_verify_exact.py` | `3,278` | Independent M2-RED exact `Fraction` verifier for all 5 `(M_single)` refutations + single-arc duals | **AST PASS / RUN PASS** |
| `cloud_ch_closure/scripts/m3_blue_exact_verify.py` | `4,801` | Independent M3-BLUE exact verifier for Theorem M3-Blue-1 (450 pairs), All-`(p,q,k)`, `n=3` separation, & M3-Blue-2 (`210/210`) | **AST PASS / RUN PASS** |
| `cloud_ch_closure/scripts/m3_red_verify_all.py` | `4,590` | Independent M3-RED exact verifier for telescoping identity & all 9 minimal counterexamples `CE1–CE6c` | **AST PASS / RUN PASS** |

---

## Strategic Next-Step Recommendations (Sharpest Zero-Overlap Attack Vectors)

1. **DIRECT ASSAULT ON SINGLE-ARC DUALITY `(M_arc)` (Highest-Leverage Unrestricted `CH(3)` Target!):**
   `(M_single)` is dead (min `n = 6`), fiberwise CFZ lifts are dead (Theorem 2.2), and weight-independent $p^*(A)$ is dead (`G_9`), **YET** single-arc duals $p = \alpha e_u + (1 - \alpha) e_v$ ($u \to v \in A$) survived **100% of 4,000+ adversarial attacks** (`0` violations)! For a fixed arc $u \to v$, the max-weight closure only couples the two shells $S_u, S_v$ via $(v, k) \in \Gamma_{uk}$ ($k \in T_u \cap S_v$). Proving that **every** $C_3$-free $(A, w)$ admits a single directed arc $u \to v$ and $\alpha \in [0, 1]$ with $\max_z (\alpha \operatorname{payoff}_u + (1-\alpha) \operatorname{payoff}_v) \le 0$ would **immediately prove full unrestricted Weighted `SNC_3` and `CH(3)`** — and requires analyzing only a **2-vertex coupled min-cut** rather than a global $n$-vertex measure!
2. **SYMPLECTIC CROSS-COPY COUPLING FOR UNIVERSAL COUPLED CFZ:**
   Because Universal Coupled CFZ holds empirically (`0 / 6,600+`) for **arbitrary** reflexive $A$ (no $C_3$-freeness needed!), its true proof is almost certainly a clean algebraic upgrade of CFZ `k = 1` (lifting $P Q = Q P$ to nested chains $B_0 \subseteq B_1 \subseteq \dots \subseteq B_d \in \mathcal{B}(A)$ by supplying the missing cross-copy companion $Y_{0, \alpha}$). Because of our Independent-Blowup Reduction (Theorem 2.4(3)), proving even the **unweighted** case suffices for all real weights $w > 0$!
3. **ARC-PRUNING / PARTITION-REFINEMENT THEORY FOR $\sigma_i(J)$ ON `B = A^2` `3slot-ONTO`:**
   Theorem 1.2 + Theorem 1.3 pin down the exact combinatorial landscape of Theorem C: replace unconstrained subspace optimization over $U_v \le W_v$ by **sub-relation incidence pruning** maximizing $\sum a_j - d_{\mathrm{eff}} + \sum (c_+(\mathcal{H}_z) - 1)$, and leverage the rigidity of $B = A^2$ (where every strongly connected `3slot-ONTO` host we found closed already at `L0`!) together with Local Astra #2's `C_3`-free `ONTO` constraint to prove $\exists J, \sigma_i(J) = \sum_{j \in I} a_j$.
4. **CLOSE THE `q = 3` NAIVE RESIDUAL PATH PERMANENTLY:**
   Theorem 3.2 and `CE1–CE6c` definitively close single-relation $p = b_1 + b_2$ and two-relation `H-TwoRel-Gap` residual charging at $q = 3$. Retain Theorem M3-Blue-1 (`AsymTwoRelBCCT.lean`) as a clean, reusable core foundation for all-$(p, q, k)$ endomorphism & BCCT arguments, without spending further compute trying to patch naive `q = 3` residual inequalities.
