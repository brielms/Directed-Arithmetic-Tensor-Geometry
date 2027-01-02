# Wave-3 Escalation Report: Closure Assault on `Universal Coupled CFZ`, High-Girth & Eulerian Circulation Duality, and All-$d$ Symplectic No-Go

**Branch:** `cloud/ch-closure` (strictly isolated inside `cloud_ch_closure/`; zero modifications to any pre-existing repository files or the `9` verified Wave-1/Wave-2 Lean modules)  
**Companion Reports:** `cloud_ch_closure/reports/cloud_closure_report.md` (Wave-1) & `cloud_ch_closure/reports/wave2_closure_report.md` (Wave-2)  
**Lean 4.35.0 Verification Manifest (Wave-1 + Wave-2 + Wave-3):** `cloud_ch_closure/lean/MANIFEST.md`  
**Toolchain:** Lean `v4.35.0` (Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`), Python 3.12 (`tools/audit_zero_float.py` verified)

---

## Executive Summary of Wave-3 Decisive Outcomes

| Wave-3 Mission | Core Target | Definitive Outcome | Headline Theorems & Certified Minimal Witnesses | Verification Status |
|---|---|---|---|---|
| **Mission 1 (RED + BLUE)** | `Universal Coupled CFZ` (arbitrary reflexive $A$, all-$q$ generalization, primal/dual theory, & all-order closure) | **ARBITRARY-REFLEXIVE (WITH DIGONS) REFUTED AT $n = 5$!** **BOTH Oriented (digon-free) AND $A_{\mathrm{asym}}$-Dominated survive `100%` AND imply full real-weighted `SNC_q` & `CH(q)` for ALL $q \ge 2$!** Unconditionally proved for **ALL finite Cayley & vertex-transitive reflexive digraphs**! | **Theorem 0 (All-$q$ Master Reduction):** `UnivCFZ => Weighted SNC_q(α) & CH(q)` for ALL $q \ge 2$; **Atomic Refutation `CE5`** ($n=5$, 2 digons, $K=2$, $w=[4,5,6,7,9]$; unw. $N=14$ on `Q6_del_20[K_w]`); **Theorem 1:** Exact Hall-Flow & Transpose-Weight Duality (`p ∈ P(A,w) ⇔ w ∈ P(A^T,p)`); **Theorems 2–3:** `A_asym`-Out-Closed & Lexicographic Prime Reductions; **Theorem 4 (FLAGSHIP):** 15-line Non-Abelian Kemperman + **ALL Cayley & Vertex-Transitive Closure** (all $w \ge 0$, all $q \ge 2$); **Theorem 6:** Exact regular-tournament uniform-$p$ threshold ($n \le 9$ YES vs `T11_reg` $n=11$ NO) | Zero-float `w3_m1_red_verify_exact.py` (`9,104` AST nodes) & `w3_m1_blue_verify_exact.py` (`11,135` AST nodes) + **Lean 4.35** (`UniversalCoupledCFZ.lean`) |
| **Mission 2 (`W3-M2`)** | High-girth ($g \ge 5$), Single-Cycle `(M_cyc)`, Eulerian Circulation Bound `(M_Euler_bound)` & Support `(M_Euler_support)` | **`(M_Euler_bound)`, `(M_Euler_support)`, `(M_unif_cyc)`, & `(UnivCFZ_Euler_support)` ALL REFUTED!** **Shell-Disjoint `(M_single)` PROVED!** **`(M_cyc)` & `(M_chordless_cyc)` survived `100%`!** | Unique min weighted refutation: `G6_bip` ($n=6, w=[1,1,1,2,2,2]$, $\phi=[0^3,(-3/2)^3]$); exact min unweighted `(M_Euler_bound)`: `G7_unw_eb` ($n=7$, CP-SAT `INFEASIBLE` $n \le 6$); min unweighted `(M_Euler_support)`: `G6_bip[1^3, I_2^3]` ($n=9$); non-bipartite `G_9` ($n=9$); girth-5 `G10_g5_eb` ($n=10$); **Shell-Disjoint Unconditional `(M_single)`** (4-line direct fractional proof, explaining `0/300+` girth-$\ge 5$ breaks!); **All-$w$ Universal Cycle Theorems** on $H_r$ (all $r \ge 2$), $C_n(1, s)$, & `G8_marc` | Zero-float `w3_m2_verify_exact.py` (`8,712` AST nodes) + **Lean 4.35** (`HighGirthAndEulerCirculation.lean`) |
| **Mission 3 (`W3-M3`)** | All-$d$ Symplectic-Lift Quadrilemma Closure & Exact Rational Saddle Anatomy Cross-Check | **ZERO escapes in `ChanVec(V, d, K)` (unconditionally closed across all $d \ge 2$)!** **All-DAG Impossibility proved for `UnivCFZ`** + Exact Saturation Equivalence! | **Theorem 1.1:** All-$d$ `GL_d(K)` Gauge Equivalence to $I_d$; **Theorem 1.2:** All-$d$ Frobenius $R_d = K[\varepsilon]/(\varepsilon^d)$ No-Go ($\det = (\det P_0)^d$, degree-0 decoupling kills `normSupportAdj`); **Theorem 1.3:** Skew-$\Gamma$ 1-line trace kill + Wall III minimal witnesses + `H_2` Wall II jump $\Delta\rho = 18 = 2n$ (`100%` budget wipeout); **Check A:** `0` maximal DAGs certify `UnivCFZ` on `7/8` killer hosts while Eulerian circulations succeed on `8/8`; **Check B:** Saturated $C_3$-free $\iff \mu_{\mathrm{univ}, A \le B} = \mu_{(M)}$ (strict gap $+7280/20883$ on `G8_marc \ {4->7}`) | Zero-float `w3_m3_verify_exact.py` (`16,075` AST nodes) + **Lean 4.35** (`HighGirthAndEulerCirculation.lean`) |
| **Mission 4 (Lean 4.35)** | Kernel-verified pure-Mathlib Wave-3 formalizations (`cloud_ch_closure/lean/`) | **2 new standalone pure-Mathlib Lean 4.35.0 modules** (total **`11` modules**, **`24,194` lines**, **`278` audited declarations** across Wave-1 + Wave-2 + Wave-3) | `UniversalCoupledCFZ.lean` (`3,783` LoC, `37` decls), `HighGirthAndEulerCirculation.lean` (`2,215` LoC, `24` decls) | Exit `0`, `0` warnings, `0` `sorry`/`native_decide`, all `#guard_msgs in #print axioms` $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$ |

---

## Wave-3 Mission 1 — Complete Resolution of Arbitrary-Reflexive `Universal Coupled CFZ`, Surviving All-$q$ Repairs, & Vertex-Transitive Closure

### 1.1 Theorem 0: All-$q$ Master Reduction (`Universal Coupled CFZ => Weighted SNC_q(α) & CH(q)` for ALL $q \ge 2$!)
For any $q \ge 2$, any finite reflexive digraph $A$ of directed girth $> q$ ($\iff \operatorname{IsCompat}(A, A^{q-1})$), any $w \ge 0$, and any probability vector $\alpha \in \Delta_{q-1}$, the nested-chain edge vector $z^{(\alpha)}(u, v) := \sum_{j=1}^{q-1} \alpha_j \mathbf{1}_{A^j}(u, v)$ lives on $E_{\mathrm{compat}}(A)$ (with $z^{(\alpha)} \equiv 1$ on $N_1 = A^\circ$!) and evaluates **identically** at every vertex $i \in V$:
$$\operatorname{UnivCFZ}_i(A, z^{(\alpha)}; w) \;=\; \sum_{j=1}^{q-1} \alpha_j \operatorname{CFZ}_i(A, A^j; w) \;=\; w(N_1(i)) - \sum_{j=2}^q \alpha_{j-1} w(N_j(i)).$$
Setting uniform $\alpha_j = \frac{1}{q-1}$ gives $\operatorname{UnivCFZ}_i(A, z^{(q)}; w) = \frac{1}{q-1}(M_q w)_i$, immediately proving **Real-Weighted `SNC_q`**, **Real-Weighted `CH(q)`** ($q w(N_1(i)) \le w(V) - w(i)$), and **Unweighted `CH(q)`** ($d^+(i) \le \lfloor (n - 1)/q \rfloor < n/q$) for **every $q \ge 2$ simultaneously**!

### 1.2 Atomic Refutation of Arbitrary-Reflexive (With Digons) & Razor-Sharp Surviving Repairs (`W3-M1-RED`)
**Refutation (`CE5`, exact minimal order $n = 5$ and minimal `2` digons):**
On the 5-vertex strongly connected reflexive relation `CE5` (directed 5-cycle `0->2->4->3->1->0` plus ONLY 2 digons `1<->2, 2<->3`, zero strict $C_3$):
- At $K = 2$ (2-step nested chain $\Delta \subseteq B_2 \subseteq B_1$ with $B_2^\circ = \{(1,0),(3,0),(3,1),(4,0),(4,1),(4,3)\}$ and $B_1^\circ \setminus B_2^\circ = \{(0,2),(0,3),(0,4),(1,4),(2,4)\}$) and integer weights $w = [4, 5, 6, 7, 9]$ ($\sum = 31$):
  - Individual CFZ `k = 1` holds on BOTH levels ($d_1 = [+1, -3, +5, -4, +1]$, $d_2 = [0, +4, -4, +5, +1]$),
  - Yet **$d_1 + d_2 = [+1, +1, +1, +1, +2] > 0$ at ALL 5 vertices** ($\operatorname{UnivCFZ} = [1/2, 1/2, 1/2, 1/2, 1]$)!
- **Exact minimality:** `n = 4` holds for ALL $4,096$ reflexive digraphs (`W3-M1-BLUE` Theorem 5 + `20/20` CP-SAT UNSAT), and `exact_digons = 1` at $n = 5$ is CP-SAT `INFEASIBLE` at all refuting weights. Deleting any single asymmetric arc or breaking either digon destroys `CE5`.
- **Smallest UNWEIGHTED counterexamples** (via exact digon-clique blowup $A[K_w]$): **`N = 14`** (`Q6_del_20[K_1,K_4,K_2,K_2,K_2,K_3]`, $K = 4$, `min = +1/4`), **`N = 16`** (`CE5[K_1,K_2,K_3,K_4,K_6]`, $K = 5$, `min = +1/5`), and **`N = 22`** ($K = 2$, `min = +1/2`).

**Two Razor-Sharp Surviving Repairs (BOTH Still Imply Full Weighted `SNC_q` & `CH(q)` for ALL $q \ge 2$!):**
Every arbitrary-reflexive counterexample (`CE5`, `Q6`, `CE7`, `CE8`) simultaneously requires **(i) $\ge 2$ digons** AND **(ii) turning OFF asymmetric arcs of $A$ inside the chain ($z < 1$ on $E_1(A)$)**:
1. **Repair 1 — Oriented (Digon-Free) `Universal Coupled CFZ`** ($A \cap A^T = \Delta$, directed $C_3$'s STILL ALLOWED!): **`100%` survived** across `51` tournaments ($n = 8..16$), `120` random oriented+$C_3$ hosts, non-Abelian Cayley graphs, `13/14` $n = 7, 8$ tournament CP-SAT `INFEASIBLE` proofs, AND CP-SAT `INFEASIBLE` at the exact refuting weights of `CE5`, `Q6`, `CE7`!
2. **Repair 2 — $A_{\mathrm{asym}}$-Dominated `Universal Coupled CFZ`** ($z \equiv 1$ on $A_{\mathrm{asym}}$, digons STILL ALLOWED!): **`100%` survived** across `CE5`, `Q6`, `CE7`, `325` digon-surgery hosts, AND CP-SAT `INFEASIBLE` at the exact refuting weights!

### 1.3 Complete Unconditional Duality, Reductions, & All-Order Closure Theorems (`W3-M1-BLUE`)
1. **Theorem 1 (Exact Hall-Flow Equivalence, Transpose-Weight Duality, Carathéodory Bound, & Tournament Transitive Blowup):**
   - `UniversalCoupledCFZ(A, w)` $\iff$ existence of a bipartite Hall-flow certificate $(p, f)$ ($p \in \Delta(V)$, supply $\sum_{e \in \Gamma^A_{ik}} f((i,k), e) \le p_i w_k$, demand $\sum_{(i,k): e \in \Gamma^A_{ik}} f((i,k), e) \ge p_a w_b$).
   - **Exact Transpose-Weight Duality:** $p \in \mathcal{P}_{\mathrm{univ}}(A, w) \iff w \in \mathcal{P}_{\mathrm{univ}}(A^T, p)$ for ALL finite reflexive $A$ and $(p, w) \in \Delta(V)^2$.
   - **Carathéodory–Uncrossing Bound:** suffices to check nested chains of length $d \le |V|$; **Tournament Blowup:** replacing vertex $i$ by transitive tournament $T_{w_i}$ proves unweighted tournaments $\iff$ real-weighted tournaments!
2. **Theorems 2 & 3 (`A_asym`-Out-Closed & Lexicographic Prime Reductions):**
   - Any nonempty $S \subseteq V$ with no asymmetric arc leaving $S$ satisfies $\operatorname{UnivCFZ}_i(A, z; w) \le \operatorname{UnivCFZ}_i(A|_S, z|_S; w|_S)$ — unconditionally closing **ALL finite symmetric reflexive relations**, **ALL preorders**, and **ALL acyclic-$A_{\mathrm{asym}}$ digraphs**, forcing every minimal CE to have **$A_{\mathrm{asym}}$ strongly connected ($n \ge 3$)**.
   - Product Hall flows lift certificates across arbitrary lexicographic substitutions $A[H_1, \dots, H_n]$ — forcing every minimal CE to be **module-free (prime)**!
3. **Theorem 4 (FLAGSHIP — 15-Line Non-Abelian Kemperman + ALL Finite Cayley & Vertex-Transitive Reflexive Digraphs!):**
   - Self-contained 15-line pure-`Finset` proof of **Non-Abelian Kemperman (1956)** ($1 \in A \cap B, A \cap B^{-1} = \{1\} \implies |AB| \ge |A| + |B| - 1$ in ANY finite group $G$) + Hall's Marriage Theorem produces a universal shift bijection $\phi : G \setminus S^{-1} \xrightarrow{\sim} G \setminus S$ certifying uniform $p = \frac{1}{|G|} \mathbf{1}$ on **ALL finite Cayley reflexive digraphs** (arbitrary digons/$C_3$'s, all $w \ge 0$).
   - Lifting via $\operatorname{Aut}(A) / \operatorname{Stab}(v_0)$ yields exact fiber identity $\operatorname{UnivCFZ}(\widetilde{A}) = |H| \cdot \operatorname{UnivCFZ}(A)$, proving `UniversalCoupledCFZ` unconditionally for **ALL finite vertex-transitive reflexive digraphs** (including non-Cayley Schreier digraphs like $A_5 / C_3$, $n = 20$), and hence **unconditional real-weighted `SNC_q(α)` & `CH(q)` for ALL $q \ge 2$ on ALL finite vertex-transitive digraphs**!
4. **Theorems 5–7 (Exact Thresholds & Separation Hierarchy):**
   - `T1_only` ($p = e_i$) holds for ALL $n \le 4$ reflexive $A$ and ALL $n \le 5$ tournaments (`obs6^op` at $n = 6$ is exact minimal, breaking ALL $k \le 3$ supports with $k_{\min} = 4$).
   - **Exact Regular-Tournament Uniform-$p$ Threshold:** holds for ALL regular tournaments $n \in \{3, 5, 7, 9\}$ and **FAILS** at exact minimal order **$n = 11$** (`T11_reg` at $w = [7, 1^{10}]$, exact payoff $+1/11 > 0$), sharply separating vertex-transitive (all $n$) from regular ($n = 11$).
   - **Rank-1 Factorized Type-2 (`factT2`):** refuted on `H_2` ($C_3$-free), **YET survived `0 / 2,535+` trials on pure tournaments** (sharpest surviving linear relaxation for an all-order tournament proof!).
   - **Exact All-$q$ Multislot Thresholds (`W3-M1-RED` Task 3):** $q = 4$ adaptive modes survived `100%` on girth $\ge 5$; exact compatibility thresholds certified across `V2–V6` (e.g., `V2` strong $A^2 \cap B^T = \Delta$ survives oriented+$C_3$ but breaks at $n = 4$ with 1 digon; `V4` triple-compatible survives arbitrary reflexive $n = 4..6$).

---

## Wave-3 Mission 2 — Eulerian Circulation Refutations, Shell-Disjoint `(M_single)` Proof, & Single-Cycle Duality (`W3-M2`)

### 2.1 Complete Refutation & Separation Table for Eulerian Circulation Duality (`w3_m2_verify_exact.py`)

| Conjecture | Verdict | Exact Minimal Weighted Witness | Exact Minimal Unweighted Witness | Notes |
|---|---|---|---|---|
| **`(M_Euler_bound)`** | **REFUTED** | **`G6_bip`** ($n = 6$, unique of `80` SC $n \le 6$), $w = [1,1,1,2,2,2]$, $\phi = [0^3, (-3/2)^3]$ (`+1/2` on all 9 arcs) | **`G7_unw_eb`** (**exact minimal $n = 7$**; CP-SAT `INFEASIBLE` $n \le 6$), $\phi$ gives $\ge +1/6$ on all 13 arcs | Also refuted on non-bipartite `G_9` ($n=9, \ge +1/2$) and girth-5 `G10_g5_eb` ($n=10, \ge +2/5$) |
| **`(M_Euler_support)`** & **`(M_unif_cyc)`** | **REFUTED** | **`G6_bip`** ($n = 6, w = [1,1,1,2,2,2], z \equiv 1$, `+1/2` on all 9 arcs; singleton $v = 3$ certifies `(M)` $\le -1$) | **`G6_bip[1^3, I_2^3]`** ($n = 9, w = [1]^9, z \equiv 1$, `+1/2` on all 18 arcs) | **Strictly weaker than `(M_Euler_bound)`**: separated unweighted at $n = 7$ (`G7_unw_eb`, 4-cycle `[1,6,4,5]` certifies $\le -1/4$) & girth 5 (`G10_g5_eb`, figure-8 certifies $\le -7/10$). Also refuted on non-bipartite `G_9`! |
| **`(UnivCFZ_Euler_support)`** | **REFUTED** | **`G6_bip`** ($n = 6, w = [1,1,1,2,2,2], z \equiv 1$, `+1/2` on all 9 arcs) | **`G6_bip[1^3, I_2^3]`** ($n = 9$, `+1/2` on all 18 arcs) | Survived `100%` on tested tournaments (`C_3, T_5, obs6, obs6^op, Paley_7`) |
| **`(M_cyc)`** & **`(M_chordless_cyc)`** | **SURVIVED `100%`** | `0` breaks across all `33` non-Ham SC $n \le 6$, `28` structured non-Ham (`Fig8_*` up to `Fig8_H2_H2` $n=17$, `K_{a,b}`), `27` rand non-Ham, & `22` chordless-cycle assaults (`G8_marc`, `H_2`, `N_3`) | `0` breaks | Arbitrary-$p$ support on a single (even chordless!) directed cycle remains unbroken |

### 2.2 High-Girth ($g \ge 5$) Surprise & Three Positive Wave-3 Theorems
1. **Shell-Disjoint Unconditional `(M_single)` Theorem (Direct 4-Line Fractional Proof — Formalized in `HighGirthAndEulerCirculation.lean`):**
   In every finite sinkless $C_3$-free digraph satisfying **(H1)** $\forall i, a \in N_i,\ N_a \subseteq S_i$ and **(H2)** $\forall i, j \in S_i,\ N_j \subseteq T_i$ (automatic for **all 5-partite digraphs** and **all orientations of undirected-girth-$\ge 6$ graphs**, including all orientations of Heawood and `PG(2,3)`!), picking $i^* \in \arg\min_v w(N_v)$ and $m = \max_{j \in S_{i^*}} z_{i^*, j} = z_{i^*, j^*}$ yields:
   $$\operatorname{payoff}_{i^*}(z; w) \;\le\; w(N_{i^*}) - (1 - m) w(N_a) - m w(N_{j^*}) \;\le\; 0 \qquad \forall z \in [0, 1]^S!$$
   Coupled with the **Bipartite Directed-Girth-$\ge 6$ Half-Side `SNC_3` Barrier** ($A^2$ antisymmetric for girth $\ge 5$), this explains why **`0 / 300+`** girth-$\ge 5/6$ hosts ever broke `(M_4vertex)` OR EVEN `(M_single)`!
2. **Universal All-$w$ Single-Cycle Theorems:**
   - **All-$r$ Handle-Circle $H_r$ ($r \ge 2$):** Step-$r$ base cycle gives $\sum_{i=0}^{3r} (w(N_i) - w(S_{i+r} \cap T_i)) = -w_{3r+2} \le 0$ for ALL $w \ge 0$!
   - **Girth-5 Circulants $C_n(1, s)$ ($s \ge 3, n \ge 3s + 2$):** Step-$s$ cycle gives $\sum (w(N_i) - w(S_{i+s} \cap T_i)) = -w(V) \le 0$ for ALL $w \ge 0$!
   - **`G8_marc`:** 4-cycle `0 -> 2 -> 1 -> 6 -> 0` gives $\sum (w(N_u) - w(S_v \cap T_u)) = -w_5 \le 0$ for ALL $w \ge 0$!
   - **Universal Coupled CFZ Exact Circulation Bound:** $\sum \lambda_u \operatorname{UnivCFZ}_u(A, z; w) \le \sum f(u,v)\, w(E_{\mathrm{compat}}(v) \cap A(u))$, giving 1-line zero-gap cycle closure whenever $A(u) \subseteq A^-(v)$ along a cycle!

---

## Wave-3 Mission 3 — Complete Closure of `ChanVec(V, d, K)` Symplectic Lifts & Exact Saddle Anatomy (`W3-M3`)

1. **Unconditional All-$d$ Symplectic-Lift No-Go Closure (`ZERO` escapes in `ChanVec(V, d, K)`):**
   - **Theorem 1.1 (`GL_d(K)` Gauge Equivalence — Formalized in `HighGirthAndEulerCirculation.lean`):** Every invertible pairing $M \in GL_d(K)$ intertwines canonically with $I_d$ via $(X, Y) \mapsto (M^T X, Y)$.
   - **Theorem 1.2 (All-$d$ Commutative Frobenius $R_d = K[\varepsilon]/(\varepsilon^d)$ No-Go — Formalized in `HighGirthAndEulerCirculation.lean`):** $\det_K(\operatorname{toBlockMat}(P)) = (\det_K P_0)^d$ is identically invariant under every nilpotent perturbation $\Delta \in \varepsilon M_n(R_d)$, and degree-0 decoupling + CFZ `k = 1` unconditionally triggers either Wall I (`codim >= 1`) or row $i_0$ having out-degree $0$ in `normSupportAdj` (`|cyclicVerts| < n`).
   - **Theorem 1.3 (Escape-Search Closure):** Skew $X$-$X$ pairing $\Gamma$ is killed in 1 line by $n \gamma = \operatorname{tr}(E_0^{-2}[F_{01}, E_0]) = 0$ (formalized in `HighGirthAndEulerCirculation.lean`); all Wall III non-symmetric ansatze are killed by minimal exact witnesses (`Asym4` $(8,10)/(10,8)$, `Ans3` $(24,22)/(22,24)$, `G8_marc` $(28,30)/(30,28)$); and on `H_2` ($n = 9, 2n = 18$), the Wall II perturbation rank jump at $E_0 = I$ hits **`Δρ = +18 == 2n`**, consuming `100%` of the `cyclic_support_card_le` budget!
2. **Exact Rational Saddle Anatomy Cross-Check (`w3_m3_verify_exact.py`, Primal == Dual Certified):**
   - **Check A (Sharp Contrast Between `(M)` and `UnivCFZ`):** Optimal $p^*_{(M)}$ is never in the Eulerian cone on any of `G6_bip`, `G8_marc`, `H_2`, `H_3`, `N3_RED`, `N3_BLUE` (DAG-supported on `4/6`), whereas for `Universal Coupled CFZ`, **`0` out of ALL maximal DAGs** certify on `G6_bip` (`0/12`), `G8_marc` (`0/13`), `H_2` (`0/16`), `H_3` (`0/19`), `N3_RED` (`0/44`), `N3_BLUE` (`0/44`), and `obs6^op` (`0/9`) — every valid dual for `UnivCFZ` MUST contain a directed cycle, and Eulerian circulations succeed on `8/8` killer hosts (note: `w3_m2` showed non-killer weights like `[1,1,1,2,2,2]` on `G6_bip` DO break `(UnivCFZ_Euler_support)`!).
   - **Check B (Exact Saturation Equivalence & Non-Saturated Strict Gap):** A $C_3$-free oriented digraph $A$ is saturated $\iff E_{\mathrm{compat}}(A) = (A^2)^\circ$, giving $\mu_{\mathrm{univ}, A \le B} = \mu_{(M)}$ identically on all `6` saturated killer instances, while deleting `4 -> 7` from `G8_marc` opens 3 extra compatible edges and strictly tightens $\mu_{(M)} = -\frac{18669}{6961}$ to $\mu_{\mathrm{univ}, A \le B} = -\frac{7}{3}$ (exact gap **$+\frac{7280}{20883} > 0$**!).

---

## Wave-3 Mission 4 — Combined Wave-1 + Wave-2 + Wave-3 Verification Summary

### 4.1 Standalone Pure-Mathlib Lean 4.35.0 Modules (`cloud_ch_closure/lean/`)
Every module compiles standalone under `lake env lean -Dweak.linter.mathlibStandardSet=true -Dweak.linter.style.whitespace=true -DautoImplicit=false` with exit `0`, `0` errors, `0` warnings, `0` `sorry`/`admit`/`native_decide`/custom axioms, and `#guard_msgs in #print axioms` strictly within `{propext, Classical.choice, Quot.sound}`:

| Wave | Module | Lines | Public Theorems | Core Verified Results | Status |
|---|---|---:|---:|---|---|
| W1 | `WeightedBCCT.lean` | `2,417` | `20` | Full Theorem A & Theorem B (real-weighted $q = 2$ BCCT, `SNC`, non-symplectic 2-slot closure) | **VERIFIED** |
| W1 | `NcRankPencil.lean` | `1,920` | `24` | Full Theorem C (`D_r`, $\sigma_i(J)$ all-size `RowConstDet`, Thm A embedding, $C_4$ calibrations) | **VERIFIED** |
| W1 | `AdaptiveBBridge.lean` | `1,263` | `13` | Full Eq. (12) Bridge (concavity, $z = 1/2$, Choquet level-sets, minimax, `(M) => SNC_3 & CH(3)`) | **VERIFIED** |
| W1 | `AsymTwoRelBCCT.lean` | `1,854` | `21` | Theorem M3-Blue-1 (real-weighted asymmetric BCCT), All-`(p,q,k)`, $n=3$ sep, $q=3$ sign-inversion | **VERIFIED** |
| W1 | `TheoremAPlusAndHierarchy.lean` | `3,049` | `36` | Theorem A+, Exact Hypergraph-Component Full-$W$ Formula, 7v `L3 > L1` separation over every field $K$ | **VERIFIED** |
| W1 | `AdaptiveBNoGoAndUncrossing.lean` | `2,091` | `22` | $C_4$ fiberwise lift No-Go, Submodular Uncrossing, Blowup Reduction, Support-Coupling, `N_3` & `G_9` seps | **VERIFIED** |
| W2 | `I3ZeroRigidity.lean` | `2,533` | `25` | Super-Theorem C1-A (`I_3 = 0, C_4`-covered $\implies G \cong C_{3r+1}(1..r)$), $\dim_{\mathbb{Q}} H^1 = 1$, Weighted `SNC_3`/`CH(3)`, `S2`/`S4` sharpness | **VERIFIED** |
| W2 | `DMLatticeBridgeAndL4.lean` | `1,741` | `37` | DM Theorem L1 & L2, Theorem B1 exact bridge, `SING_IN_A_FAIL`, trivial-lattice $\iff$ unweighted `SNC_3` CE, No-Pruning Lemma, char-free `L4 > L3` | **VERIFIED** |
| W2 | `CycleCirculationAndSymplecticChains.lean` | `1,328` | `19` | Acyclic local-sink obstruction, chordless $C_4$, Exact Eulerian Circulation Bound, `C_4` `(M_arc,1/2)` refutation, Harmonic Arc, All-$d$ Symplectic $\Omega_L = -\Omega_T$, E1/E2 & Saturated Collapse | **VERIFIED** |
| **W3** | **`UniversalCoupledCFZ.lean`** | **`3,783`** | **`37`** | **All-$q$ Master Reduction (`UnivCFZ => Weighted SNC_q & CH(q)` for all $q \ge 2$), Hall-Flow & Transpose-Weight Duality, `A_asym`-Out-Closed & Prime Reductions, 15-line Non-Abelian Kemperman + ALL Cayley & Vertex-Transitive Closure, Regular-Tournament `n ≤ 9` vs `T11_reg`, & Atomic `CE5` ($n=5$, 2 digons) Refutation** | **VERIFIED** |
| **W3** | **`HighGirthAndEulerCirculation.lean`** | **`2,215`** | **`24`** | **General-girth $|K| < g$ acyclic obstruction, $g \ge 5 \implies A^2$ antisymm, Shell-Disjoint Unconditional `(M_single)` Theorem, Exact Potential Refutations (`G6_bip`, `G7_unw_eb`), `UnivCFZ` Zero-Gap Cycle Bound, Universal All-$w$ Cycles (`G8_marc`, $C_n(1,s)$), & All-$d$ Symplectic No-Go (`GL_d` gauge, Frobenius $R_d$ $\det = (\det P_0)^d$, Skew-$\Gamma$ trace kill)** | **VERIFIED** |
| **TOTAL** | **`11` pure-Mathlib Lean 4.35.0 modules** | **`24,194`** | **`278`** | **Wave-1 (`6` mod, `12,594` LoC, `136`) + Wave-2 (`3` mod, `5,602` LoC, `81`) + Wave-3 (`2` mod, `5,998` LoC, `61`)** | **ALL 11 VERIFIED** |

### 4.2 Pure-Stdlib Zero-Float Verification Suite (`12` Scripts, `118,716` AST Nodes, ALL `AST PASS` & `RUN PASS`)

| Wave | Script (`cloud_ch_closure/scripts/`) | AST Nodes | Scope Certified (Zero Float, Zero `/`, Stdlib-Only) |
|---|---|---:|---|
| W1 | `verify_cloud_closure.py`, `m2_red_verify_exact.py`, `m3_blue_exact_verify.py`, `m3_red_verify_all.py` | `27,972` | Complete Wave-1 Missions 1–3 certifications |
| W2 | `w2_a_red_verify_exact.py`, `w2_a_blue_verify_exact.py`, `w2_b_verify_exact.py`, `w2_c_verify_exact.py` | `45,718` | Complete Wave-2 Missions A–C certifications |
| **W3** | **`w3_m1_red_verify_exact.py`** | **`9,104`** | **`CE5` ($n=5$, $K=2,3,5$), unw. $N=14,16,22$, tight $|p^*|_{\min} = 4$ duals (`G8_marc`, `obs6^op`, `G6_bip`), all-$q$ chain checks, & multislot `V2–V6` exact refutations** |
| **W3** | **`w3_m1_blue_verify_exact.py`** | **`11,135`** | **Theorems 0–7: all-$q$ reduction, Hall/transpose duality, `obs6^op[obs6, 1^5]` product flow, Non-Abelian Kemperman + non-Cayley $A_5/C_3$, $n=5$ tournament Farkas, `T11_reg` $n=11$ threshold, & `factT2` on `H_2`** |
| **W3** | **`w3_m2_verify_exact.py`** | **`8,712`** | **`G6_bip` ($n=6$/unw. $n=9$), `G7_unw_eb` ($n=7$) separation, `G_9`, `G10_g5_eb`, Shell-Disjoint `(M_single)`, & All-$w$ universal cycles (`H_r`, $C_n(1,s)$, `G8_marc`)** |
| **W3** | **`w3_m3_verify_exact.py`** | **`16,075`** | **`GL_d` gauge, $R_d$ No-Go, Wall III witnesses, `H_2` Wall II `Δρ=18=2n`, exact primal==dual saddles on all 8 killer hosts, all-DAG impossibility for `UnivCFZ`, & `G8_nonsat` strict gap `+7280/20883`** |
| **TOTAL** | **`12` independent pure-stdlib verifiers** | **`118,716`** | **`0` floats, `0` `/`, `0` warnings, `0` `__pycache__`, exit `0`** |

---

## Sharpest Surviving Frontiers After Wave-3

1. **Oriented (Digon-Free) `Universal Coupled CFZ` & Pure-Tournament `factT2`:** Arbitrary-reflexive (with digons) is cleanly dead at $n = 5$ (`CE5`), while **Oriented (digon-free)** and **$A_{\mathrm{asym}}$-Dominated** `Universal Coupled CFZ` survived `100%` of attacks AND imply full real-weighted `SNC_q` & `CH(q)` for **every $q \ge 2$**! Crucially, on pure tournaments (which are equivalent to unweighted tournaments by Theorem 1D), the rank-1 factorized relaxation **`factT2` survived `0 / 2,535+` trials** — proving `factT2` on prime strongly connected tournaments (exploiting Transpose-Weight Duality `p ∈ P(T, w) ⇔ w ∈ P(T^T, p)`!) is the sharpest direct algebraic/combinatorial assault on the tournament case.
2. **Single-Cycle Arbitrary-$p$ Duality `(M_cyc)` & Directed-Girth-$\ge 5$ `(M_single)`:** Uniform circulations (`(M_Euler_bound)`, `(M_Euler_support)`, `(M_unif_cyc)`) are cleanly dead at $n = 6$ / unweighted $n = 7, 9$, while **non-uniform arbitrary-$p$ weights on a SINGLE (even chordless!) directed cycle `(M_cyc)`** survived `100%` of non-Hamiltonian and Hamiltonian assaults, and **`(M_single)` survived `100%` across `300+` directed-girth-$\ge 5$ hosts** (proved unconditionally for all shell-disjoint / 5-partite / undirected-girth-$\ge 6$ orientations!).
3. **Beyond `ChanVec(V, d, K)` for Multi-Relation Symplectic Proofs:** Wave-3 Mission 3 permanently closes static bilinear channel lifts in `ChanVec(V, d, K)` across all $d \ge 2$ (zero escapes); any future algebraic proof of Oriented `Universal Coupled CFZ` must move beyond bilinear `ChanVec` to a genuinely non-linear / flag-bundle / Hall-flow duality mechanism.
