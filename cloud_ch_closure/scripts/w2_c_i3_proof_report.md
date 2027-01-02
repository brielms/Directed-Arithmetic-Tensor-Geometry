# Wave-2 Mission C Report: Complete Proof of the `I_3 = 0` Rigidity Super-Theorem (Part C1) & Exhaustive Weaponization Audit of Theorem M3-Blue-1 (Part C2)

**Agent:** W2-C  
**Branch:** `cloud/ch-closure` (strictly isolated in `cloud_ch_closure/scripts/w2_c_*`)  
**Exact Verification:** `python3 -u -B -W error tools/audit_zero_float.py cloud_ch_closure/scripts/w2_c_verify_exact.py` (`5,986` AST nodes, `0` floats, `0` `/`, stdlib-only, **AST PASS / RUN PASS**).

---

## Executive Summary

| Part | Target | Definitive Verdict | Headline Breakthrough |
|---|---|---|---|
| **Part C1** | Carbon #2's `I_3 = 0` Rigidity Conjecture | **PROVED COMPLETELY — AND STRICTLY STRENGTHENED!** | **Super-Theorem C1-A:** Every finite $C_3$-free oriented graph $G$ with $I_3(G) = 0$, $E \neq \emptyset$, and **every arc lying in a directed $C_4$** (strictly weaker than $\operatorname{diam}(G) \le 3$, with **ZERO saturation hypothesis!**) is **literally isomorphic to $C_{3r+1}(1, \dots, r)$** ($n = 3r + 1, r \ge 1$). No nontrivial blowups even have $\operatorname{diam} \le 3$; $\dim_{\mathbb{Q}} H^1(\mathcal{C}_3(G)) = 1$ and Weighted `SNC_3` / `CH(3)` follow unconditionally in 5 lines. Dropping $\operatorname{diam} \le 3$ to $\operatorname{diam} = 4$ is **provably sharp** (explicit 7v non-circulant `diam=4`, and explicit 9v `diam=4` witness with $\dim_{\mathbb{Q}} H^1(\mathcal{C}_3(G)) = 0$). **Complete Lean 4.35 Blueprint included below!** |
| **Part C2** | Weaponizing Theorem M3-Blue-1 (`AsymTwoRelBCCT.lean`) Against `CH(3)` / `(M_arc)` | **EXACT CLASSIFICATION + 2 NEW ENDOMORPHISMS + BRUTALLY HONEST NO-GO FOR `CH(3)` / `(M_arc)`** | Complete audit of all `20` universally valid quadruples $(A_1, A_2, S_1, S_2)$: **(1) Maximal-Pair Pointwise Collapse Theorem** (kills all `9` maximal-pair quadruples including $(A, \overline{A^T} \cup \Delta, A, S_2)$); **(2) Saturated $C_3$-Free Singleton Collapse** ($A^2 = \overline{A^T} \cup \Delta \implies |\operatorname{Ext}(A, A^2)| = 1$, collapsing $(1, 2, 1)$ to $\sum w_v(w(N^-) - w(N^+)) \equiv 0$ on every saturated $\operatorname{diam} \le 3$ host!); **(3) Two brand-new unconditional endomorphisms E1 & E2** beyond `all_pqk`, where **E2** on $(A, B', A, B')$ is the unique saturated-active non-symplectic inequality; **(4) Exact $n=4$ `C_4` separation** proving E2 cannot descend to singleton `AvgCFZ` or couple multiple $B'$'s for `(M_arc)` / `CH(3)`. |

---

# PART C1: Complete Proof of the `I_3 = 0` Rigidity Super-Theorem

## 1. Computational Confirmation & Sharpness Landscape (CP-SAT, $n = 4..13$)

All scripts: `w2_c_i3_cpsat.py`, `w2_c_i3_diam3_cpsat.py`, `w2_c_i3_lemmas_probe.py`, `w2_c_i3_core_probe.py`, `w2_c_m3b1_deep_audit.py`.

1. **Exact CP-SAT Exhaustion under $\operatorname{diam}(G) \le 3$ (`w2_c_i3_diam3_cpsat.py`):**
   - For $n \in \{5, 6, 8, 9, 11\}$: **PROVED `INFEASIBLE`** (`0` twin-free saturated $C_3$-free $I_3 = 0$ graphs of diameter $\le 3$).
   - For $n \in \{4, 7, 10\}$: **PROVED `INFEASIBLE`** for both non-$r$-regular and $r$-regular with any non-tournament $N^+(u)$; uniquely $C_4(1)$, $C_7(1,2)$, $C_{10}(1,2,3)$.
   - For $n \in \{4..11\}$: `F-twin non-ext-twin` ($N_F(u) = N_F(v)$ without external twins) **PROVED `INFEASIBLE`**.
2. **Axiom-Minimization Discovery (`w2_c_i3_lemmas_probe.py`, `w2_c_i3_core_probe.py`):**
   - Even **WITHOUT saturation** and **WITHOUT $\operatorname{dist}(\text{non-edge}) \le 3$**, forcing **ONLY** `C_3-free + I_3 = 0 + every arc lies in a directed C_4` proved **UNSAT** for an out-cherry ($u \to a, u \to b, \{a, b\} \in F$) across all $n = 4..9$.
   - Assumption-core extraction isolated an **11-vertex, 4-$C_4$ finite contradiction** (requiring $C_4$'s ONLY on $u \to a$, $u \to b$, $p_1 \to b$, and $u \to r$!).
3. **Exact Sharpness at $\operatorname{diam}(G) = 4$ (Certified in `w2_c_verify_exact.py`):**
   Dropping $\operatorname{diam} \le 3$ (or `every arc lies in a C_4`) breaks **every** conclusion of the theorem immediately:

| Certified Witness | $n$ | SC & Saturated & $C_3$-free & $I_3=0$ | Twin-Free | Exact $\operatorname{diam}$ | Local Tourn. | $\dim_{\mathbb{Q}} H^1(\mathcal{C}_3(G))$ | Key Failure |
|---|---:|---|---|---:|---|---:|---|
| $C_4[T_2, 1, 1, 1]$ | 5 | Yes | No | **4** | Yes | 1 | Nontrivial blowup has $\operatorname{diam} = 4$ (arc $(0, 4)$ not in any $C_4$) |
| $C_7(1,2)[T_2, 1^6]$ | 8 | Yes | No | **4** | Yes | 1 | Nontrivial blowup has $\operatorname{diam} = 4$ (arc $(0, 7)$ not in any $C_4$) |
| `S1_n6_diam5_h1_1` | 6 | Yes | **Yes** | 5 | **No** | 1 | Non-circulant twin-free; out-cherry $(5; 0, 4)$ |
| `S2_n7_diam4_h1_1` | 7 | Yes | **Yes** | **4** | **No** | 1 | Non-circulant twin-free at $\operatorname{diam} = 4$; out-cherry $(1; 3, 6)$ |
| `S3_n7_diam6_h1_0_Ftwin` | 7 | Yes | **Yes** | 6 | **No** | **0** | Breaks $H^1 = 1$ AND has $N_F(0) = N_F(6)$ without external twins! |
| `S4_n9_diam4_h1_0` | 9 | Yes | **Yes** | **4** | **No** | **0** | **Exact $\operatorname{diam} = 4$ refutation of BOTH substitution AND $\dim H^1 = 1$!** |

---

## 2. Complete Zero-Gap Mathematical Proofs

Let $G = (V, E)$ be a finite oriented graph: $E \subseteq V \times V$ is irreflexive ($x \not\to x$) and asymmetric ($x \to y \implies y \not\to x$). Write $x \sim_F y$ (or $\{x, y\} \in F$) for $x \neq y \land x \not\to y \land y \not\to x$.
- **$C_3$-free:** $\forall x, y, z,\ x \to y \land y \to z \implies z \not\to x$.
- **$I_3(G) = 0$:** $\neg \exists x, y, z,\ (x \sim_F y) \land (y \sim_F z) \land (x \sim_F z)$.
- **$C_4$-covered:** $\forall x, y,\ x \to y \implies \exists p, q,\ y \to p \land p \to q \land q \to x$.

Notice that if $|V| \ge 2$ and $\operatorname{diam}(G) \le 3$, then $G$ is strongly connected, $E \neq \emptyset$, and $G$ is **$C_4$-covered**: for any arc $x \to y$, since $\operatorname{dist}(y, x) \le 3$ and $y \neq x$, $y \not\to x$ (asymmetry), and $\neg \exists w,\ y \to w \to x$ ($C_3$-freeness), a shortest $y \leadsto x$ path must have length exactly $3$, giving $y \to p \to q \to x$.

### Helper Lemmas (2 lines each)
- **Helper 0 ($C_4$ Diagonals):** If $x \to y \to z \to w \to x$ in a $C_3$-free oriented graph, then $x, y, z, w$ are pairwise distinct, $x \sim_F z$, and $y \sim_F w$.
  *Proof:* Adjacent pairs are distinct by irreflexivity; $x \neq z$ by asymmetry of $x \to y \to z$; $x \not\to z$ since $x \to z \to w \to x$ is a $C_3$; $z \not\to x$ since $x \to y \to z \to x$ is a $C_3$. Thus $x \sim_F z$, and symmetrically $y \sim_F w$. $\blacksquare$
- **Helper 1 ($I_3 = 0$ Trichotomy):** If $x \sim_F y$, $y \sim_F z$, and $x \neq z$, then $x \to z \lor z \to x$.
  *Proof:* Otherwise $x \sim_F z$, forming an $F$-triangle $\{x, y, z\}$. $\blacksquare$

---

### Lemma A (Purely Local 4-$C_4$ Proof of Local-Tournament Structure)
> **Lemma A:** Let $G = (V, E)$ be an oriented graph (not even required to be finite, connected, or saturated!) that is **$C_3$-free**, **$I_3(G) = 0$**, and **$C_4$-covered**. Then $G$ is a **local tournament**: for every $u \in V$, both $N^+(u)$ and $N^-(u)$ are tournaments (hence transitive tournaments).

**Complete Proof (Zero Induction, 4 Directed $C_4$'s, Every Distinctness Checked).**
By arc-reversal symmetry (which preserves oriented, $C_3$-free, $I_3 = 0$, and $C_4$-covered), it suffices to show $N^+(u)$ is a tournament for every $u \in V$. Suppose for contradiction that $u \to a$, $u \to b$, and $a \sim_F b$.

1. **First two $C_4$'s ($u \to a$ and $u \to b$):** By $C_4$-coverage and Helper 0, there exist $p_1, q_1, p_2, q_2$ with
   $$u \to a \to p_1 \to q_1 \to u \quad (u \sim_F p_1,\ a \sim_F q_1), \qquad u \to b \to p_2 \to q_2 \to u \quad (u \sim_F p_2,\ b \sim_F q_2).$$
2. **Cross-arcs $q_1 \to b$ and $q_2 \to a$:** Since $q_1 \to u \to b$, asymmetry gives $q_1 \neq b$. From $a \sim_F q_1$, $a \sim_F b$, Helper 1 gives $q_1 \to b \lor b \to q_1$; $C_3$-freeness on $q_1 \to u \to b$ forbids $b \to q_1$, so **$q_1 \to b$**. Symmetrically **$q_2 \to a$**.
3. **Ordering $p_1, p_2 \in N_F(u)$:** If $p_1 = p_2$, then $b \to p_2 = p_1 \to q_1 \to b$ is a $C_3$, impossible. Thus $p_1 \neq p_2$, and by Helper 1 on $u \sim_F p_1$, $u \sim_F p_2$, either $p_1 \to p_2$ or $p_2 \to p_1$. By symmetry swapping $(a, p_1, q_1) \leftrightarrow (b, p_2, q_2)$, assume WLOG **$p_1 \to p_2$**.
4. **Forced $p_1 \sim_F q_2$ and $p_1 \to b$:** Since $u \sim_F p_1$ and $q_2 \to u$, we have $p_1 \neq q_2$. $p_1 \not\to q_2$ (else $q_2 \to a \to p_1 \to q_2$ is a $C_3$) and $q_2 \not\to p_1$ (else $p_1 \to p_2 \to q_2 \to p_1$ is a $C_3$), hence **$p_1 \sim_F q_2$**. Next, $u \sim_F p_1$ and $u \to b$ give $p_1 \neq b$; Helper 1 on $p_1 \sim_F q_2$, $b \sim_F q_2$ gives $p_1 \to b \lor b \to p_1$; $b \not\to p_1$ (else $p_1 \to q_1 \to b \to p_1$ is a $C_3$), so **$p_1 \to b$**.
5. **Third $C_4$ ($p_1 \to b$):** By $C_4$-coverage and Helper 0, there exist $r, s$ with
   $$p_1 \to b \to r \to s \to p_1 \qquad (p_1 \sim_F r,\ b \sim_F s).$$
   Since $u \to b \to r$, asymmetry gives $u \neq r$. Helper 1 on $u \sim_F p_1$, $p_1 \sim_F r$ gives $u \to r \lor r \to u$; $r \not\to u$ (else $u \to b \to r \to u$ is a $C_3$), so **$u \to r$**.
6. **Forced $q_2 \to s$:** Since $s \to p_1$ and $p_1 \sim_F q_2$, we have $s \neq q_2$. Helper 1 on $b \sim_F s$, $b \sim_F q_2$ gives $s \to q_2 \lor q_2 \to s$. If $s \to q_2$: note $q_2 \to u \to r \implies r \neq q_2$, $r \not\to q_2$ ($q_2 \to u \to r$ is $C_3$), and $q_2 \not\to r$ ($r \to s \to q_2$ is $C_3$), giving $r \sim_F q_2$; then $\{p_1, r, q_2\}$ is an $F$-triangle, contradicting $I_3 = 0$. Therefore **$q_2 \to s$**.
7. **Forced $p_2 \sim_F s$, $u \to s$, $q_2 \to r$, $r \not\to p_2$:**
   - $s \to p_1 \to p_2 \implies p_2 \neq s$ (asymmetry); $p_2 \not\to s$ ($s \to p_1 \to p_2$ is $C_3$); $s \not\to p_2$ ($p_2 \to q_2 \to s$ is $C_3$). Hence **$p_2 \sim_F s$**.
   - $b \sim_F s$ and $u \to b \implies u \neq s$; Helper 1 on $u \sim_F p_2$, $p_2 \sim_F s$ gives $u \to s \lor s \to u$; $s \not\to u$ ($u \to r \to s$ is $C_3$). Hence **$u \to s$**.
   - $q_2 \to u \to r \implies q_2 \neq r$; Helper 1 on $p_1 \sim_F r$, $p_1 \sim_F q_2$ gives $q_2 \to r \lor r \to q_2$; $r \not\to q_2$ ($q_2 \to u \to r$ is $C_3$). Hence **$q_2 \to r$**.
   - By $C_3$-freeness on $p_2 \to q_2 \to r$, **$r \not\to p_2$**.
8. **Fourth $C_4$ ($u \to r$):** By $C_4$-coverage and Helper 0, there exist $p_3, q_3$ with
   $$u \to r \to p_3 \to q_3 \to u \qquad (u \sim_F p_3,\ r \sim_F q_3).$$
   Note $p_3 \neq p_1$ (since $r \to p_3$ while $p_1 \sim_F r$) and $p_3 \neq p_2$ (since $r \to p_3$ while $r \not\to p_2$). By Helper 1 on $u \sim_F p_2$, $u \sim_F p_3$, either $p_3 \to p_2$ or $p_2 \to p_3$:
   - **Branch 1 ($p_3 \to p_2$):**
     - $u \sim_F p_3$ and $q_2 \to u \implies p_3 \neq q_2$; $p_3 \not\to q_2$ ($q_2 \to r \to p_3$ is $C_3$); $q_2 \not\to p_3$ ($p_3 \to p_2 \to q_2$ is $C_3$) $\implies$ **$p_3 \sim_F q_2$**.
     - $u \sim_F p_3$ and $u \to b \implies p_3 \neq b$; Helper 1 on $p_3 \sim_F q_2$, $b \sim_F q_2$ gives $p_3 \to b \lor b \to p_3$; $p_3 \not\to b$ ($b \to r \to p_3$ is $C_3$) $\implies$ **$b \to p_3$**.
     - Helper 1 on $u \sim_F p_1$, $u \sim_F p_3$ ($p_1 \neq p_3$) gives $p_1 \to p_3 \lor p_3 \to p_1$; $p_3 \not\to p_1$ ($p_1 \to b \to p_3$ is $C_3$) $\implies$ **$p_1 \to p_3$**.
     - $q_3 \to u \to b \implies b \neq q_3$; $b \not\to q_3$ ($q_3 \to u \to b$ is $C_3$); $q_3 \not\to b$ ($b \to p_3 \to q_3$ is $C_3$) $\implies$ **$b \sim_F q_3$**.
     - $q_3 \to u \to s \implies s \neq q_3$; Helper 1 on $b \sim_F q_3$, $b \sim_F s$ gives $s \to q_3 \lor q_3 \to s$; $s \not\to q_3$ ($q_3 \to u \to s$ is $C_3$) $\implies$ **$q_3 \to s$**.
     - $u \sim_F p_1$ and $q_3 \to u \implies p_1 \neq q_3$; Helper 1 on $r \sim_F q_3$, $r \sim_F p_1$ gives $p_1 \to q_3 \lor q_3 \to p_1$. Yet $p_1 \not\to q_3$ ($q_3 \to s \to p_1$ is $C_3$) AND $q_3 \not\to p_1$ ($p_1 \to p_3 \to q_3$ is $C_3$). **Contradiction!**
   - **Branch 2 ($p_2 \to p_3$):**
     - Helper 1 on $u \sim_F p_1$, $u \sim_F p_3$ ($p_1 \neq p_3$) gives $p_1 \to p_3 \lor p_3 \to p_1$; $p_3 \not\to p_1$ ($p_1 \to p_2 \to p_3$ is $C_3$) $\implies$ **$p_1 \to p_3$**.
     - $u \sim_F p_1$ and $q_3 \to u \implies p_1 \neq q_3$; Helper 1 on $r \sim_F q_3$, $r \sim_F p_1$ gives $p_1 \to q_3 \lor q_3 \to p_1$; $q_3 \not\to p_1$ ($p_1 \to p_3 \to q_3$ is $C_3$) $\implies$ **$p_1 \to q_3$**.
     - $q_3 \to u \to s \implies s \neq q_3$; $s \not\to q_3$ ($q_3 \to u \to s$ is $C_3$); $q_3 \not\to s$ ($s \to p_1 \to q_3$ is $C_3$) $\implies$ **$s \sim_F q_3$**.
     - $q_3 \to u \to b \implies b \neq q_3$; Helper 1 on $s \sim_F q_3$, $b \sim_F s$ gives $b \to q_3 \lor q_3 \to b$; $b \not\to q_3$ ($q_3 \to u \to b$ is $C_3$) $\implies$ **$q_3 \to b$**.
     - $u \sim_F p_2$ and $q_3 \to u \implies p_2 \neq q_3$; $p_2 \not\to q_3$ ($q_3 \to b \to p_2$ is $C_3$); $q_3 \not\to p_2$ ($p_2 \to p_3 \to q_3$ is $C_3$) $\implies$ **$p_2 \sim_F q_3$**.
     - Now $p_2 \sim_F s$, $s \sim_F q_3$, and $p_2 \sim_F q_3$: $\{p_2, s, q_3\}$ is an $F$-triangle, contradicting $I_3 = 0$! **Contradiction!** $\blacksquare$

---

### Theorem C1-A (Super-Theorem: Exact Classification of $C_3$-Free, $I_3 = 0$, $C_4$-Covered Oriented Graphs)
> **Theorem C1-A:** Let $G = (V, E)$ be a finite oriented graph with $E \neq \emptyset$ that is **$C_3$-free**, **$I_3(G) = 0$**, and **$C_4$-covered** (in particular, holds for every finite $C_3$-free oriented graph on $n \ge 2$ vertices with $I_3(G) = 0$ and $\operatorname{diam}(G) \le 3$, **without** assuming saturation!). Then:
> 1. $n = |V| = 3r + 1$ for some integer $r \ge 1$, and **$G \cong C_{3r+1}(1, 2, \dots, r)$**;
> 2. $G$ is automatically saturated, twin-free, $r$-regular, $\operatorname{diam}(G) = 3$;
> 3. $\dim_{\mathbb{Q}} H^1(\mathcal{C}_3(G)) = 1$;
> 4. For every real weight vector $w \in \mathbb{R}^V$, $\sum_{v \in V} (w(N_2(v)) + w(N_3(v)) - 2 w(N_1(v))) = 0$, so **Weighted `SNC_3` and Weighted `CH(3)` hold unconditionally**.

**Complete Proof.**
1. **Automatic strong connectivity:** Pick any arc $u_0 \to v_0 \in E$. By $C_4$-coverage and Helper 0, $u_0 \to v_0 \to p_0 \to q_0 \to u_0$ with $u_0 \sim_F p_0$. Every $z \in V \setminus \{u_0, p_0\}$ must be adjacent (in $E \cup E^T$) to at least one of $u_0, p_0$ (else $\{u_0, p_0, z\}$ is an $F$-triangle). Hence $G$ is weakly connected; since every arc lies in a directed $C_4$, replacing any backward arc along a weak walk by the 3 forward arcs of its $C_4$ proves **$G$ is strongly connected** (and $n \ge 4$, $N^+(u) \neq \emptyset$, $N^-(u) \neq \emptyset$ for all $u$).
2. **Round Hamilton cycle (Self-contained 12-line proof of roundness):**
   By Lemma A, for every $u \in V$, $N^+(u)$ and $N^-(u)$ are finite nonempty $C_3$-free tournaments, hence strict linear orders (transitive tournaments). Let $s(u)$ be the unique source of $N^+(u)$ and $p(u)$ be the unique sink of $N^-(u)$:
   - **(M+):** $u \to w \land w \neq s(u) \implies s(u) \to w$.
   - **(M-):** $w \to v \land w \neq p(v) \implies w \to p(v)$.
   For $v = s(u)$: if $w \in N^-(v) \setminus \{u\}$, since $N^-(v)$ is a tournament either $w \to u$ or $u \to w$; $u \to w$ would force $w \in N^+(u) \setminus \{v\}$ so $v = s(u) \to w$, contradicting $w \to v$. Thus $w \to u$ for all $w \in N^-(v) \setminus \{u\}$, meaning **$p(s(u)) = u$**. Symmetrically **$s(p(v)) = v$**, so $s : V \to V$ is a bijection with inverse $p$.
   Let $C = \{s^k(u_0) : k \in \mathbb{N}\}$ be a cycle of $s$. If $C \neq V$, strong connectivity yields an arc $z \to x$ with $z \notin C$ and $x \in C$. Since $z \notin C$, for every $y \in C$ with $z \to y$ we have $z \neq p(y) \in C$, so (M-) gives $z \to p(y)$. Iterating around the finite cycle $C$ gives $C \subseteq N^+(z)$. This is impossible because $C$ is a directed cycle while $N^+(z)$ is a $C_3$-free tournament (hence a strict linear order, acyclic)! Thus $C = V$, and writing $v_i := s^{i \bmod n}(u_0)$ ($i \in \mathbb{Z}$) gives a cyclic ordering $v_0, \dots, v_{n-1}$ with $s(v_i) = v_{i+1}$ and $p(v_i) = v_{i-1}$.
3. **Contiguous cyclic intervals & monotone lift $f : \mathbb{Z} \to \mathbb{Z}$:**
   For each $i \in \mathbb{Z}$, let $d^+(i) := |N^+(v_i)| \in \{1, \dots, n-2\}$ (since $v_i \to v_{i+1}$ and $v_{i-1} \to v_i$). By (M-), if $v_i \to v_{i+k}$ with $2 \le k \le n - 1$, then $v_i \neq v_{i+k-1} = p(v_{i+k})$ so $v_i \to v_{i+k-1}$. Thus $\{k \in \{1, \dots, n-1\} : v_i \to v_{i+k}\}$ is downward-closed and nonempty, hence equals $\{1, \dots, d^+(i)\}$!
   Set $f(i) := i + d^+(i)$. Then $i < f(i) \le i + n - 2$ and $f(i + n) = f(i) + n$. Moreover $f(i) \le f(i + 1)$: if $d^+(i) = 1$, $f(i) = i + 1 < i + 2 \le f(i + 1)$; if $d^+(i) \ge 2$, then $v_i \to v_{i + d^+(i)}$ with $v_{i + d^+(i)} \neq v_{i+1} = s(v_i)$, so (M+) gives $v_{i+1} \to v_{i + d^+(i)}$, whence $d^+(i) - 1 \le d^+(i + 1)$, i.e., $f(i) \le f(i + 1)$.
4. **Two exact inequalities on $f^3$:**
   - **Upper bound ($C_3$-free $\implies f^3(i) \le i + n - 1$):** Put $j = f(i)$ and $k = f(j)$. Since $i < j \le i + n - 2$, $v_i \to v_j$. If $k \ge i + n$, then $j < i + n \le f(j)$ gives $v_j \to v_{i+n} = v_i$, contradicting asymmetry. Thus $j < k < i + n$ and $v_j \to v_k$. If $f(k) \ge i + n$, then $k < i + n \le f(k)$ gives $v_k \to v_i$, forming the $C_3$ $v_i \to v_j \to v_k \to v_i$, contradiction. Hence **$f^3(i) \le i + n - 1$**.
   - **Lower bound ($C_4$-covered $\implies f^3(i + 1) \ge i + n$):** Applying $C_4$-coverage to $v_i \to v_{i+1}$ gives $v_{i+1} \to x \to y \to v_i$. Lifting step-by-step in $\mathbb{Z}$ gives integers $i + 1 < a \le f(i + 1)$, $a < b \le f(a) \le f^2(i + 1)$, and $b < c \le f(b) \le f^3(i + 1)$ with $v_c = v_i$. Since $c > i$ and $c \equiv i \pmod n$, $c \ge i + n$, whence **$f^3(i + 1) \ge i + n$**.
5. **Exact arithmetic collapse to $C_{3r+1}(1, \dots, r)$:**
   For every $i \in \mathbb{Z}$, $f^3(i) \le i + n - 1 < i + n \le f^3(i + 1)$. Since $f$ is weakly increasing, $f(i) = f(i + 1)$ would give $f^3(i) = f^3(i + 1)$, impossible. Therefore $f(i + 1) - f(i) \ge 1$ for all $i \in \mathbb{Z}$. Summing over one period:
   $$n \;=\; f(n) - f(0) \;=\; \sum_{i=0}^{n-1} \bigl(f(i + 1) - f(i)\bigr) \;\ge\; n.$$
   Hence $f(i + 1) - f(i) = 1$ for all $i \in \mathbb{Z}$, so $f(i) = i + r$ for a constant $r = d^+(0) \ge 1$. Plugging into $f^3(0) \le n - 1 < n \le f^3(1)$ gives $3r \le n - 1 < n \le 3r + 1$, forcing **$n = 3r + 1$** and $v_i \to v_j \iff (j - i) \bmod (3r + 1) \in \{1, \dots, r\}$, i.e., **$G \cong C_{3r+1}(1, \dots, r)$**!
6. **Cohomology $\dim_{\mathbb{Q}} H^1(\mathcal{C}_3(C_{3r+1}(1, \dots, r))) = 1$:**
   In $C_{3r+1}(1, \dots, r)$, the transitive triangles are precisely $\{(i, i + a, i + a + b) : a, b \ge 1,\ a + b \le r\}$ (since $2 \le a + b \le 2r < 3r + 1$, $i \to i + a + b \iff a + b \le r$). By induction on $d \in \{1, \dots, r\}$, a 1-cocycle $\phi \in Z^1(\mathcal{C}_3(G))$ is uniquely determined by $c(i) := \phi(i, i + 1)$ via $\phi(i, i + d) = \sum_{t=0}^{d-1} c(i + t)$, and conversely every $c : \mathbb{Z}_n \to \mathbb{Q}$ defines a valid 1-cocycle. The winding-number functional $W(\phi_c) := \sum_{i=0}^{n-1} c(i)$ is surjective onto $\mathbb{Q}$ with exact kernel $B^1(\mathcal{C}_3(G))$ (since $c(i) = f(i+1) - f(i)$ has a periodic solution $f$ iff $\sum c(i) = 0$). Hence $H^1(\mathcal{C}_3(G); \mathbb{Q}) \cong \mathbb{Q}$, dimension $1$.
7. **Unconditional Weighted `SNC_3` & Weighted `CH(3)`:**
   In $C_{3r+1}(1, \dots, r)$, for every $v$, $N_1(v) = \{v+1..v+r\}$, $N_2(v) = \{v+r+1..v+2r\}$, $N_3(v) = \{v+2r+1..v+3r\}$. Hence every $x \in \mathbb{Z}_{3r+1}$ lies in $N_1(v), N_2(v), N_3(v)$ for exactly $r, r, r$ vertices $v$, respectively, giving
   $$\sum_{v \in \mathbb{Z}_{3r+1}} \bigl(w(N_2(v)) + w(N_3(v)) - 2 w(N_1(v))\bigr) \;=\; \sum_{x} w_x (r + r - 2r) \;\equiv\; 0,$$
   so $\exists v,\ w(N_2(v)) + w(N_3(v)) \ge 2 w(N_1(v))$ (and for $w \ge 0$, $\exists v,\ w(N^+(v)) \le \frac{r}{3r+1} W < \frac{1}{3} W$). $\blacksquare$

---

### Bonus Theorem C1-B (Exact Blowup Theorem — Where Substitutions Live!)
> **Theorem C1-B (Saturated Local-Tournament Rigidity — Zero $I_3 = 0$ and Zero $\operatorname{diam} \le 3$ Needed!):**
> Every finite, strongly connected, $C_3$-free, **saturated local tournament** on $n \ge 2$ vertices is a **substitution (lexicographic blowup with transitive-tournament fibers) over $C_{3r+1}(1, \dots, r)$** ($r \ge 1$). Moreover, $\operatorname{diam}(G) = 3$ iff $G$ is twin-free ($G \cong C_{3r+1}(1, \dots, r)$), and $\operatorname{diam}(G) = 4$ for every nontrivial blowup.

**Proof Sketch (10 lines):**
1. By strong induction on $n$, if $G$ has external twins $u, v$, saturation forces $u \to v$ (else $M_{uv} = N^+(u) \cap N^-(v) = \emptyset$), and $G - v$ retains SC, $C_3$-free, saturated, and local tournament, inserting $v$ back into $u$'s transitive-tournament fiber.
2. In the twin-free case, steps 2–3 of Theorem C1-A yield the round Hamilton cycle with $N^+(v_i) = \{v_{i+1}, \dots, v_{f(i)}\}$. For every $i$, $v_{f(i)+1} \not\to v_i$ (else $v_i \to v_{f(i)} \to v_{f(i)+1} \to v_i$ is $C_3$), so $v_i \sim_F v_{f(i)+1}$. Saturation on $\{v_i, v_{f(i)+1}\}$ yields a 2-path $v_{f(i)+1} \to \cdot \to v_i$, i.e., $f^2(f(i) + 1) \ge i + n$, while $C_3$-freeness gives $f^3(i) \le i + n - 1$.
3. Thus $f(j) = f(j + 1) \implies j \notin \operatorname{im}(f)$ (else $j = f(i)$ gives $i + n \le f^2(f(i)+1) = f^2(f(i)) \le i + n - 1$, contradiction) $\implies$ $v_j$ and $v_{j+1}$ have identical external out- AND in-neighborhoods, i.e., external twins! Twin-freeness forces $f(j + 1) \ge f(j) + 1$ for all $j$, collapsing $f(i) = i + r$ and $n = 3r + 1$ exactly as before!
4. Finally, any nontrivial blowup has external twins $u \to v$, and any $v \leadsto u$ path projects to a nonempty closed walk in $C_{3r+1}(1, \dots, r)$ (length $\ge 4$ by $C_3$-freeness), while $v \to u+r \to u+2r \to u+3r \to u$ achieves length $4$. $\blacksquare$

---

## 3. Lean 4.35.0 Formalization Blueprint (Ready for Mission D!)

Target standalone pure-Mathlib module: `cloud_ch_closure/lean/I3ZeroRigidity.lean` (~450–600 lines, zero `DATG/` modifications, strict linters, axioms $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$).

### Module Architecture & Dependency DAG
```
Section 1: OrientedGraph & Hypotheses (IsOriented, IsC3Free, NonEdge, IsI3Zero, IsC4Covered, HasDiamLeThree)
  ├── helper_c4_diagonals          (10 lines: x → y → z → w → x ⇒ x ~_F z ∧ y ~_F w)
  ├── helper_i3_trichotomy         (5 lines:  x ~_F y ∧ y ~_F z ∧ x ≠ z ⇒ x → z ∨ z → x)
  └── isC4Covered_of_diamLeThree   (12 lines: diam ≤ 3 ∧ C3Free ⇒ C4Covered)

Section 2: Lemma A — Local Tournament Theorem (~120 lines, zero induction!)
  ├── outNbhd_isTournament_aux     (WLOG branch p1 → p2: Steps 4–8, pure first-order tactics!)
  ├── outNbhd_isTournament         (15 lines: symmetry swap on p1 ↔ p2)
  └── inNbhd_isTournament          (5 lines: apply outNbhd_isTournament to G.reverse!)

Section 3: Roundness of C_3-Free Strongly Connected Local Tournaments (~150 lines)
  ├── stronglyConnected_of_c4Covered_i3Zero  (25 lines: weak conn via {u0, p0} + C4 reversal)
  ├── exists_unique_source_of_c3Free_tourn   (30 lines: max outdeg element in finite nonempty C3-free tournament)
  ├── succ_pred_inverse                      (25 lines: p(s(u)) = u ∧ s(p(v)) = v, plus M+ and M-)
  ├── succ_single_orbit                      (30 lines: C ≠ univ ⇒ ∃ z ∉ C with C ⊆ N+(z), contradicts acyclicity)
  └── cyclicOrder_outInterval                (40 lines: v_i := s^i(u0), N+(v_i) = {v_{i+1}..v_{f(i)}}, monotone periodic f : ℤ → ℤ)

Section 4: Exact Circulant Rigidity Collapse (~80 lines)
  ├── lift_iter3_le_of_c3Free      (15 lines: f^[3] i ≤ i + n - 1)
  ├── lift_iter3_ge_of_c4Covered   (20 lines: i + n ≤ f^[3] (i + 1))
  ├── lift_eq_add_const            (25 lines: f(i+1) - f(i) ≥ 1 ∧ ∑_{i<n} (f(i+1)-f(i)) = n ⇒ f(i) = i + r)
  └── main_i3Zero_c4Covered_iso_circulant    (20 lines: ∃ r ≥ 1, n = 3r + 1 ∧ Nonempty (G ≃g Circulant (3*r+1) r))

Section 5: Corollaries — Cohomology H^1 = Q, Weighted SNC_3 / CH(3), & Sharpness Witnesses (~120 lines)
  ├── circulant_h1_dim_eq_one      (45 lines: explicit winding-number linear equiv Z¹(C_3(C_{3r+1})) ⧸ B¹ ≃ₗ[ℚ] ℚ)
  ├── circulant_weighted_snc3      (20 lines: ∑_v (w(N2)+w(N3)-2w(N1)) = 0 ⇒ ∃ v, w(N2)+w(N3) ≥ 2 w(N1))
  ├── diam_ge_four_of_extTwins     (15 lines: u → v external twins ⇒ dist(v, u) ≥ 4, so no nontrivial blowup has diam ≤ 3)
  └── sharp_n7_diam4_witness       (30 lines: Fin 7 explicit certified witness S2_n7_diam4_h1_1 via `decide`)
```

**Key Lean 4.35 Implementation Tips for Mission D:**
- In Section 2 (`Lemma A`), define `def NonEdge (G : OrientedGraph V) (x y : V) : Prop := x ≠ y ∧ ¬ G.adj x y ∧ ¬ G.adj y x`. Because every single step of Lemma A is purely propositional (`C3Free`, `I3Zero`, `asymm`, `irrefl`), **avoid `Finset` completely in Section 2** — Section 2 doesn't even need `[Fintype V]` or `[DecidableEq V]`!
- In Section 3 (`succ_single_orbit`), prove acyclicity of any $C_3$-free tournament directly by defining a strict order `lt x y := G.adj x y` (`IsStrictOrder` since `irrefl` and `trans`: $x \to y \to z \implies x \to z$ by tournament + $C_3$-free!) and using `WellFounded.not_lt_min` on the finite cycle $C \subseteq N^+(z)$ — **5 lines in Mathlib**!
- In Section 4 (`lift_eq_add_const`), use `Finset.sum_eq_sum_iff_of_le` on `Finset.range n` with `f (i + 1) - f i ≥ 1` and telescoping `Finset.sum_range_sub` to get `∀ i < n, f (i + 1) - f i = 1` in 10 lines!
- For `circulant_h1_dim_eq_one`, define `Cocycle` and `Coboundary` as `Submodule ℚ (Edge → ℚ)`, construct the linear map `winding : Cocycle →ₗ[ℚ] ℚ` (`ϕ ↦ ∑ i : ZMod n, ϕ (i, i+1)`), prove `Function.Surjective winding` (via indicator on a single step) and `LinearMap.ker winding = Coboundary` (via partial sums `g(k) = ∑_{t < k} c(t)`), and conclude `Module.finrank ℚ (Cocycle ⧸ Coboundary) = 1` via `LinearEquiv.finrank_eq` (`Submodule.quotKerEquivOfSurjective`)!

---

# PART C2: Exhaustive Weaponization Audit of Theorem M3-Blue-1 Against `CH(3)`

Recall **Theorem M3-Blue-1** (`AsymTwoRelBCCT.lean`): for reflexive $A_1 \cap A_2^T = \Delta$, reflexive $S_1 \subseteq A_1, S_2 \subseteq A_2$ with $(S_1 \subseteq A_2 \lor S_2 \subseteq A_1)$, and $w \ge 0$, every locally saturated (and every lex-minimal) $(H_1, H_2) \in \operatorname{Ext}(A_1, A_2)$ satisfies
$$\Phi_w(R_1, R_2) \;\le\; \Phi_w(H_1, H_2), \qquad R_i := S_i \backslash H_i, \quad \Phi_w(F_1, F_2) := \sum_{v \in V} w_v \bigl(b_{S_2}(v F_1) + b_{S_1}(v F_2)\bigr).$$

## 1. Complete Catalog of All 20 Universally Valid Quadruples

Over the canonical reflexive vocabulary $\{\Delta, A, B', A^2, \overline{A^T} \cup \Delta, \overline{(A^2)^T} \cup \Delta\}$ definable from a reflexive $C_3$-free digraph $A$ (with intermediate $A \subseteq B' \subseteq A^2$), exhaustive search (`w2_c_weaponize_m3b1.py`, `w2_c_m3b1_deep_audit.py`) found **exactly 20** nontrivial universally valid quadruples $(A_1, A_2, S_1, S_2)$ (up to swapping $1 \leftrightarrow 2$), partitioning cleanly into **4 structural regimes**:

| Regime | Quadruples $(A_1, A_2, S_1, S_2)$ | Count | Unique Maximal? | Saturated $C_3$-free Behavior ($A^2 = \overline{A^T} \cup \Delta$) | Unconditional Endomorphism $(F_1, F_2) \in \operatorname{Ext}(A_1, A_2)$ |
|---|---|---:|---|---|---|
| **I. Maximal Pairs** | $(A, \overline{A^T}\cup\Delta, A, S_2)$ ($S_2 \in \{A, B', A^2, \overline{A^T}\cup\Delta, \overline{(A^2)^T}\cup\Delta\}$); $(A^2, \overline{(A^2)^T}\cup\Delta, S_1, S_2)$ (4 quads) | 9 | **Yes** (`|Ext| = 1`) | Singleton maximal pair | None needed — collapses to **pointwise set inclusion** (Thm C2.1) |
| **II. $(A, A^2)$ Family** | $(A, A^2, A, A)$, $(A, A^2, A, A^2)$, $(A, A^2, A, B')$ | 3 | No (for unsat $A$) | **Collapses to singleton maximal pair!** (Thm C2.2) | `(R1 A, R2 A)` on $(A, A^2, A, A)$ [`(1,2,1)`]; **NEW E1:** `(R1 A, R2 A u A^2)` on $(A, A^2, A, A^2)$! |
| **III. Intermediate $(A, B')$** | $(A, B', A, A)$, $(A, B', A, B')$ | 2 | No (even on sat $A$!) | **NON-SINGLETON on saturated $A$!** | **NEW E2:** `(R1 u A, R2 A u B')` on BOTH $(A, B', A, A)$ & $(A, B', A, B')$! |
| **IV. $(A, A)$ & $\overline{(A^2)^T}\cup\Delta$** | $(A, A, A, A)$; $(A, \overline{(A^2)^T}\cup\Delta, A, S_2)$ (2 quads); $(B', \overline{(A^2)^T}\cup\Delta, S_1, S_2)$ (3 quads) | 6 | No | Collapses to $(A, A)$ [standard $q=2$ BCCT] and $(B', A)$ [same as Regime III] | `(R1 A, R2 A)` on $(A, A, A, A)$ only (`(R1 A, R2 A u cA2T)` fails on $P_4$!) |

---

## 2. Four Exact Structural Theorems on Weaponizing M3-Blue-1

### Theorem C2.1 (Maximal-Pair Pointwise Collapse Theorem)
For **any** maximal compatible pair $(H_1, H_2)$ ($H_2 = \overline{H_1^T} \cup \Delta$) and any reflexive $S_1 \subseteq H_1 \cap H_2$, $S_2 \subseteq H_2$:
1. $\Phi_w(H_1, H_2) = \sum_{(y, z) \in P_{\mathrm{RHS}}} w_y w_z$, where $P_{\mathrm{RHS}} := \{(y, z) : z \in (H_1 S_2)(y) \setminus R_1(y)\}$.
2. $\Phi_w(R_1, R_2) = \sum_{(y, z) \in P_{\mathrm{LHS}}^{(1)}} w_y w_z + \sum_{(y, z) \in P_{\mathrm{LHS}}^{(2)}} w_y w_z$, where $P_{\mathrm{LHS}}^{(1)} := \{(y, z) : z \in (R_1 S_2)(y) \setminus R_1(y)\}$ and $P_{\mathrm{LHS}}^{(2)} := \{(y, z) : y \in (z R_2) S_1 \setminus (z R_2)\}$.
3. **$P_{\mathrm{LHS}}^{(1)} \cap P_{\mathrm{LHS}}^{(2)} = \emptyset$ and $P_{\mathrm{LHS}}^{(1)} \cup P_{\mathrm{LHS}}^{(2)} \subseteq P_{\mathrm{RHS}}$!**

*Proof:* Since $H_2(u, v) \iff \neg H_1^\circ(v, u)$, we have $y \in (v H_2) S_1 \setminus (v H_2) \iff H_1^\circ(y, v) \land \exists x \in S_1^{\circ -}(y),\ \neg H_1^\circ(x, v) \iff v \in H_1^\circ(y) \setminus R_1(y)$. Combining with $v \in (H_1 S_2)(y) \setminus H_1(y)$ yields $P_{\mathrm{RHS}}$ exactly. Likewise $v R_2 = \{u : \neg(H_1^\circ S_2)(u, v)\}$, so $(y, z) \in P_{\mathrm{LHS}}^{(2)} \iff (H_1^\circ S_2)(y, z) \land \exists x \in S_1^{\circ -}(y),\ \neg(H_1^\circ S_2)(x, z)$. If $z \in (R_1 S_2)(y)$, then $\exists u,\ R_1(y, u) \land S_2(u, z)$; for any $x \in S_1^{\circ -}(y)$, $R_1 = S_1 \backslash H_1$ gives $H_1(x, u)$, and $x \neq u$ (else $S_1^\circ(x, y) \land H_1(y, x)$ violates $S_1 \subseteq H_2$), whence $(H_1^\circ S_2)(x, z)$ holds! Thus $P_{\mathrm{LHS}}^{(2)}$ is disjoint from $(R_1 S_2)(y)$ (hence from both $R_1(y)$ and $P_{\mathrm{LHS}}^{(1)}$), and lies in $P_{\mathrm{RHS}}$. $\blacksquare$

**Impact:** Every maximal pair — in particular the unique pair $(A, \overline{A^T} \cup \Delta)$ of $\operatorname{Ext}(A, \overline{A^T} \cup \Delta)$ for **any** $S_2 \in \{A, B', A^2, \overline{A^T} \cup \Delta\}$ — yields **ONLY** a trivial entrywise pair-set inclusion carrying zero global expansion power!

---

### Theorem C2.2 (Saturated $C_3$-Free Singleton Collapse of $\operatorname{Ext}(A, A^2)$)
On **every saturated** $C_3$-free digraph $A$ (including all $C_{3r+1}(1, \dots, r)$, all $N_d$, `G6_bip`, and every maximal $C_3$-free graph — into which every counterexample to unweighted `CH(3)` embeds without decreasing $\delta^+$):
1. **$A^2 = \overline{A^T} \cup \Delta$** identically (every non-edge has a 2-path in both directions by saturation; no reverse arc has a 2-path by $C_3$-freeness).
2. Therefore **$\operatorname{Ext}(A, A^2) = \{(A, A^2)\}$ is a SINGLETON maximal pair!**
3. Consequently, on every saturated $C_3$-free digraph $A$, **both** $(A, A^2, A, A)$ and $(A, A^2, A, A^2)$ collapse to the pointwise inclusion of Theorem C2.1; in particular, on every saturated $\operatorname{diam} \le 3$ host with $R_1 = \Delta, R_2 = A$, the $(1, 2, 1)$ endomorphism inequality telescopes identically to
   $$T_1 + T_2 \;=\; \sum_{v \in V} w_v \Bigl[ \bigl(w(N_2(v)) - w(N_1(v))\bigr) + \bigl(w(N_3(v)) - w(N_2(v))\bigr) \Bigr] \;=\; \sum_{v \in V} w_v \bigl(w(N^-(v)) - w(N^+(v))\bigr) \;\equiv\; 0!!$$
   (Verified exact `0` on `C4`, `G6_bip`, `Circ7(1,2)`, `N2=C8(1,3)`, `N3=C11(1,2,4)` in `w2_c_verify_exact.py`!)

---

### Theorem C2.3 (Two Brand-New Unconditional Endomorphisms E1 & E2 Beyond `all_pqk`)
1. **Endomorphism E1 — Asymmetric $(A, A^2, A, A^2)$:**
   For every $C_3$-free reflexive $A$ and $(H_1, H_2) \in \operatorname{Ext}(A, A^2)$ with $R_1 = A \backslash H_1$, $R_2 = A^2 \backslash H_2$, we have unconditionally **$(R_1 A,\ R_2 A \cup A^2) \in \operatorname{Ext}(A, A^2)$**.
   *Proof:* $A \subseteq R_1 A$ and $A^2 \subseteq R_2 A \cup A^2$ are immediate. For compatibility:
   - $(R_1 A) \cap (R_2 A)^T = \Delta$: $R_1(v, x) \land A(x, y) \land R_2(y, z) \land A(z, v) \implies H_1(z, x) \land H_2(x, z)$ (since $A \subseteq A^2$) $\implies x = z \implies v = x = y$.
   - $(R_1 A) \cap (A^2)^T = \Delta$: $R_1(v, x) \land A(x, y) \land A(y, t) \land A(t, v) \implies H_1(t, x) \land A^2(x, t) \implies H_1(t, x) \land H_2(x, t) \implies x = t \implies A(x, y) \land A(y, x) \implies x = y \implies H_1(v, y) \land H_2(y, v) \implies v = y$. $\blacksquare$
   At a lex-minimizer $(H_1, H_2) \in \operatorname{Ext}(A, A^2)$, this yields the genuinely asymmetric unconditional inequality (strictly outside `all_pqk` since $S_1 = A \neq A^2 = S_2$):
   $$\sum_{v \in V} w_v \Bigl[ \bigl(b_{A^2}((v R_1) A) - b_{A^2}(v R_1)\bigr) + \bigl(b_A((v R_2) A \cup v A^2) - b_A(v R_2)\bigr) \Bigr] \;\ge\; 0.$$
   *(Certified on all `243/243` pairs in $\operatorname{Ext}(C_5, C_5^2)$ with gap $+18$ at $w=(10,10,1,1,1)$, and on $C_6$ with gap $+134$ at $w=(9,1,8,2,7,3)$; collapses on saturated $A$ by Thm C2.2.)*

2. **Endomorphism E2 — Intermediate $(A, B', A, B')$ (Saturated-Active, Non-Symplectic!):**
   For **every** reflexive $A \subseteq B'$ with $A \cap (B')^T = \Delta$ (even with $C_3$'s allowed, and **active even on saturated $C_3$-free $A$** for strictly intermediate $A \subsetneq B' \subsetneq A^2$!) and $(H_1, H_2) \in \operatorname{Ext}(A, B')$ with $R_1 = A \backslash H_1$, $R_2 = B' \backslash H_2$, we have unconditionally **$(R_1 \cup A,\ R_2 A \cup B') \in \operatorname{Ext}(A, B')$**.
   *Proof:* $A \cap (B')^T = \Delta$ and $R_1 \cap (B')^T \subseteq H_1 \cap H_2^T = \Delta$. For $A \cap (R_2 A)^T$: $A(v, y) \land R_2(y, z) \land A(z, v) \implies H_2(v, z) \land H_1(z, v)$ (since $A \subseteq B'$) $\implies v = z \implies H_1(v, y) \land H_2(y, v) \implies v = y$. For $R_1 \cap (R_2 A)^T$: $R_1(v, y) \land R_2(y, z) \land A(z, v) \implies H_1(z, y) \land H_2(y, z) \implies y = z \implies H_1(v, y) \land H_2(y, v) \implies v = y$. $\blacksquare$
   At a lex-minimizer $(H_1, H_2) \in \operatorname{Ext}(A, B')$, this yields the **unique saturated-active, non-symplectic set-level inequality** from Theorem M3-Blue-1 beyond $q = 2$ BCCT:
   $$\sum_{v \in V} w_v \Bigl[ \bigl(b_{B'}(v R_1 \cup v A) - b_{B'}(v R_1)\bigr) + \bigl(b_A((v R_2) A \cup v B') - b_A(v R_2)\bigr) \Bigr] \;\ge\; 0.$$

---

### Theorem C2.4 (Exact $n = 4$ `C_4` Separation & Brutally Honest Verdict on `(M_arc)` and `CH(3)`)
At $R_1 = R_2 = \Delta$, the vertex-$v$ summand of E2 equals
$$\operatorname{AvgCFZ\_gap}_v(A, B'; w) \;:=\; w((AB')(v)) + w((B'A)(v)) - 2 w(A(v)) - 2 w(B'(v)) + 2 w_v \;\le\; -2 \operatorname{CFZ}_v(A, B'; w).$$
**Exact $n = 4$ Refutation of Singleton `AvgCFZ` (Certified in `w2_c_verify_exact.py`):**
On $A = C_4$, $B' = C_4 + \{1 \to 3, 3 \to 1\}$ ($A \subseteq B' \subseteq A^2$), and strictly positive weights $w = (1, 3, 1, 3)$:
- **Every single vertex** $v \in \{0, 1, 2, 3\}$ satisfies $\operatorname{AvgCFZ\_gap}_v = \mathbf{-1 < 0}$ (whereas standard $\operatorname{CFZ}_v = (-1, 0, -1, 0) \le 0$);
- Across all `9/9` extensions in $\operatorname{Ext}(C_4, B')$, E2 holds with $\Phi_w(R_1, R_2) = 32 \le \Phi_w(H_1^*, H_2^*) = 32 < 38 = \Phi_w(R_1 \cup A, R_2 A \cup B')$ **precisely because $R_1, R_2$ expand to non-singleton rows** ($1 R_1 = \{1, 2\}, 3 R_1 = \{0, 3\}, 0 R_2 = \{0, 1\}, 2 R_2 = \{2, 3\}$)!

### Brutally Honest Final Verdict for Part C2
1. **What exact new unconditional inequalities beyond CFZ `k = 1` and $q = 2$ BCCT does Theorem M3-Blue-1 yield on $C_3$-free $(A, w)$?**
   Exactly **three**:
   - The $(1, 2, 1)$ coupled rooted-set inequality on unsaturated $C_3$-free digraphs;
   - **Endomorphism E1** on $(A, A^2, A, A^2)$ (asymmetric $b_{A^2} + b_A$ on unsaturated $C_3$-free digraphs);
   - **Endomorphism E2** on $(A, B', A, B')$ (saturated-active, non-symplectic set-level inequality for intermediate $A \subseteq B' \in \mathcal{B}(A)$).
2. **Do ANY of them directly attack `(M_arc)` or `CH(3)`?**
   **NO — provably blocked by three independent structural walls:**
   - **Wall 1 (Saturated Collapse):** On saturated $C_3$-free digraphs (the exact maximal reduction class for unweighted `CH(3)`), $A^2 = \overline{A^T} \cup \Delta$ forces $|\operatorname{Ext}(A, A^2)| = 1$, collapsing $(1, 2, 1)$ and **E1** to trivial pointwise pair-set inclusions (and $(1, 2, 1)$ to $\sum w_v(w(N^-) - w(N^+)) \equiv 0$).
   - **Wall 2 (Single-$B'$ Non-Coupling & Fixed-$w$ Row Aggregation):** Even **E2** operates on one fixed binary $B'$ at a time (with a $B'$-dependent minimizer $(H_1^*(B'), H_2^*(B'))$) and aggregates rows strictly with weight $p \propto w$. Wave-1 Mission 2 already proved that single-$B'$ CFZ `k = 1` is insufficient for `(M)`/`(M_arc)` and that fixed $p \propto w$ fails `(M)` on $G_9$.
   - **Wall 3 (Set-Level Non-Descent):** Already on $C_4$ ($w = (1, 3, 1, 3)$), E2's singleton form (`AvgCFZ_gap`) is strictly negative ($-1$) at every vertex, proving E2 is fundamentally a set-level boundary inequality and does not sharpen CFZ `k = 1` on singletons.

**Strategic Takeaway for the `CH(3)` Campaign:**
- **Part C1 is a MASSIVE positive breakthrough:** Carbon #2's `I_3 = 0` Rigidity Conjecture is **100% PROVED** (in fact strictly strengthened without saturation, and with a 100% self-contained ~500-line Lean 4.35 blueprint ready for immediate Mission D formalization!), permanently closing the $\alpha(E_{\text{adj}}) \le 2$ (`I_3 = 0`, $\operatorname{diam} \le 3$ / $C_4$-covered) regime of `CH(3)`!
- **Part C2 cleanly closes the book on M3-Blue-1 for `CH(3)`:** Theorem M3-Blue-1 gives two beautiful new unconditional asymmetric endomorphisms (E1, E2) for DATG core theory, **not** an attack vector on `(M_arc)` or `CH(3)`; attacking `CH(3)` via Eq. (12) / `(M_arc)` genuinely requires a multi-$B'$ coupled mechanism (like Universal Coupled CFZ / cross-copy symplectic coupling) or structural rigidity beyond two-relation BCCT.
