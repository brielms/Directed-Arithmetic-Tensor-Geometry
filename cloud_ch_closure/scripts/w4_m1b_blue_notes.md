# W4-M1B-BLUE Proof Notes & Lean 4.35 Blueprint: `A_asym`-Dominated Universal Coupled CFZ — Exact Dual Polytope, Semicomplete/Quasi-Transitive/Degree-1 All-Order Closures, Independent-Set Blowup, & Sharp Digon-Symmetrization Polytope No-Go

**Author:** W4-M1B-BLUE (Wave-4 Mission 1 — Prong 1B: Digon-Symmetrization Induction & Semicomplete/Oriented Proof Architecture)  
**Branch:** `cloud/ch-closure` (strictly isolated under `cloud_ch_closure/scripts/w4_m1b_blue_*`; zero modifications to any pre-existing repository or Wave-1/2/3 files)  
**Pure-Stdlib Zero-Float Verification Suite:** [`w4_m1b_blue_verify_exact.py`](file:///home/antigravity/brielms/Directed-Arithmetic-Tensor-Geometry/cloud_ch_closure/scripts/w4_m1b_blue_verify_exact.py) (`[AST PASS]` 15,419 AST nodes, 0 floats, 0 `/`, stdlib-only; `[RUN PASS]` exit 0, 0 warnings, 0 `__pycache__` under `python3 -u -B -W error tools/audit_zero_float.py`)

---

## Executive Summary of All-Order Proofs & Exact Separations

| # | Result | Scope | Headline Theorem | Proof Mechanism & Exact Verification |
|---|---|---|---|---|
| **Theorem 1** | **Exact Dual Polytope $\mathcal{P}_{\mathrm{univ}}^{\mathrm{asym}}(A, w)$, 1-Homogeneity, Exact Transpose-Weight Duality, All-$q$ Bridge, & Kakutani Self-Dual Fixed Point** | **ALL** finite reflexive $A$, **ALL** $w \ge 0$, **ALL** $q \ge 2$ | Exact simplified payoff `c_i + ∑_{E_sym} - ∑_{U_asym} max`; exact dual `AsymDomHallFlowCert(p, f, u)` with Global Asymmetric-Pool Balance; exact **Transpose-Weight Duality** $p \in \mathcal{P}_{\mathrm{univ}}^{\mathrm{asym}}(A, w) \iff w \in \mathcal{P}_{\mathrm{univ}}^{\mathrm{asym}}(A^T, p)$; **`AsymDomUnivCFZ` still implies full real-weighted `SNC_q(\alpha)` & `CH(q)` for EVERY $q \ge 2$!** | 5-line zero-LP algebraic sufficiency; LP Strong Duality & global-pool biclique equivalence; involution $(a, b) \mapsto (b, a)$ preserving $C_{\mathrm{asym}}, U_{\mathrm{asym}}, \Gamma^{\mathrm{sym}}$; Kakutani closed-graph self-dual fixed point $p^* \in \mathcal{P}_{\mathrm{univ}}^{\mathrm{asym}}(A, p^*)$. Certified across all 8 rational certs & $q = 3..6$ (`CHECK 1`). |
| **Theorem 2** | **FLAGSHIP #1 — Unconditional All-Order Semicomplete Closure (Tournaments + Arbitrary Digons) & One-Sided Sharpness** | **ALL** finite semicomplete reflexive $A$ ($E_{\mathrm{sym}} = \emptyset$, arbitrary digons!), **ALL** $w \ge 0$ | **Single-vertex $p = e_{v^*}$ (`f = 0, u = 0`) certifies `AsymDomUnivCFZ(A, w)` unconditionally:** $\exists v^* \in V,\ w(N^+_{\mathrm{asym}}(v^*)) \le w(C_{\mathrm{asym}}(v^*))$! | Self-contained 10-line **Weighted Median Order** with digon cancellation ($\mathbf{1}_{A(x,y)} - \mathbf{1}_{A(y,x)} = \mathbf{1}_{E_{\mathrm{asym}}(x,y)} - \mathbf{1}_{E_{\mathrm{asym}}(y,x)}$), prefix strong induction over bad indices, and 5-line topology-free $\varepsilon$-perturbation for $w_i = 0$. **Theorem 2B:** Exact witnesses (`refl_n5`, `semi_n6_C1`, `semi_n6_C2`) prove BOTH one-sided halves $C_1 = (A \cdot B_0) \setminus A$ and $C_2 = (B_0 \cdot A) \setminus A$ fail with digons — so $C_{\mathrm{asym}} = C_1 \cup C_2$ is razor-sharp (`CHECK 2`, 876 digraphs incl. all 27 $n=3$ & all 729 $n=4$). |
| **Theorem 3** | **All-Order Structural Reductions & Universal Independent-Set Blowup (`unweighted ⇔ real-weighted`)** | **ALL** finite reflexive $A$, **ALL** $w \ge 0$ | **3A:** $A_{\mathrm{asym}}$-out-closed row dominance (closes sinks, symmetric, preorders, acyclic-$A_{\mathrm{asym}}$ + digons; reduces minimal CEs to SC $A_{\mathrm{asym}}$). **3B:** Exact product certificate $(P, F, U)$ across arbitrary lexicographic substitutions $A[H_i]$ (prime reduction). **3C:** **Universal Independent-Set Blowup** $A[\Delta_{w_1}, \dots, \Delta_{w_n}]$ preserves `univCFZRow` identically for **ALL** reflexive $A$ (arbitrary digons & non-edges!), proving `unweighted ⇔ real-weighted` for BOTH `Oriented` and `AsymDomUnivCFZ` while preserving orientedness, girth $> q$, bipartiteness, & digon-freeness! **3D:** All vertex-transitive reflexive digraphs + invariant digons. | Direct algebraic proofs (`CHECK 3`: crossing-digon out-closed dominance, 15-vertex `CE5[Delta_2, G6_bip, T_3, K_2, C_3]` lifted cert with `bal=-41, |F|=17, |U|=7`, and exact blowup identity on `CE5` $N=16$, `Q6_delboth` $N=22$, `G6_bip` $N=12$ preserving $C_3$-freeness). |
| **Theorem 4** | **FLAGSHIP #2 — Unconditional All-Order Quasi-Transitive Closure (With Arbitrary Digons!)** | **ALL** finite quasi-transitive reflexive $A$ ($\forall u,v,w,\ A(u,v) \land A(v,w) \implies A(u,w) \lor A(w,u)$), **ALL** $w \ge 0$ | **Single-vertex $p = e_{v^*}$ certifies `AsymDomUnivCFZ(A, w)` unconditionally** for ALL finite real-weighted quasi-transitive reflexive digraphs (strictly generalizing all tournaments, semicomplete, preorders, extended semicomplete $H[\Delta_{m_i}]$, & iterated compositions)! | 100% self-contained elementary proof of **Bang-Jensen–Huang (1995) Decomposition**: Lemma QT.1 (8-line $E_{\mathrm{sym}}$-component modularity & semicomplete quotient) + Lemma QT.2 (9-step proof that strongly connected $|V| \ge 2 \implies E_{\mathrm{sym}}$ disconnected via non-cut vertex + all-or-nothing SCC poset condensation) + Theorem 2 + Theorem 3A/3B (`CHECK 4`: exhaustive on ALL 1,136 QT digraphs $n=2..4$ + 60 constructive single-vertex certs $n=4..9$). |
| **Theorem 5** | **FLAGSHIP #3 — Unconditional All-Order Closure of $\Delta^+(A_{\mathrm{asym}}) \le 1$ and $\Delta^-(A_{\mathrm{asym}}) \le 1$ (With Arbitrary Digons & Non-Edges!)** | **ALL** finite reflexive $A$ with $\Delta^+(A_{\mathrm{asym}}) \le 1$ or $\Delta^-(A_{\mathrm{asym}}) \le 1$ (incl. `CE5` & all $C_L$ + chordal digons!), **ALL** $w \ge 0$ | **Single-vertex $p = e_r$ (explicit closed-form `(e_r, f, u)`) certifies `AsymDomUnivCFZ(A, w)` unconditionally** for ALL functional-asymmetric + arbitrary-digon digraphs! | Reduction to $A_{\mathrm{asym}}$-out-closed cycle $C_L$ ($L \ge 3$) + arbitrary chordal digons; 6-line telescoping bound at predecessor $r$ of $w_{\min}$ + explicit closed-form shift/overflow flow routing any chordal-digon `C_asym` hits into global-pool overflow $u$ (`CHECK 5`: `CE5`, ALL 544 chordal-digon $C_5/C_6$, & $40 \times 2$ random $n=6..12$ digraphs). |
| **Theorem 6** | **Exact Atomic Separations, Sharp $n = 4$ Digon-Symmetrization Polytope No-Go, & All-Reflexive Residual Endomorphism** | Exact rational witnesses & all-reflexive `Ext(A, B_0)` | **6A:** Exact separation of `AsymDomUnivCFZ` vs arbitrary-reflexive `UniversalCoupledCFZ` (`CE5` $+1/2$ vs single-vertex `-4`; `Q6_delboth` $+1/2$ vs `-2`; `CE7` $+1/2$ vs `-3`; `obs6^op` $k=4 \to 1$; `G6_bip` $1\text{v}$ fails at all 6 vertices $+1$ while $2\text{v}$ $p=\frac{1}{2}(e_0+e_5)$ gives `-1`). **6B (Sharp $n = 4$ Digon-Symmetrization No-Go):** For $A \to A' = A \cup \{(v, u)\}$, $\mathcal{P}_{\mathrm{univ}}^{\mathrm{asym}}(A, w) \cap \mathcal{P}_{\mathrm{univ}}^{\mathrm{asym}}(A', w) \neq \emptyset$ ALWAYS holds for $n \le 3$, while at exact minimal order **$n = 4$**, BOTH inclusions fail ($C_4$) AND **$\mathcal{P}_{\mathrm{univ}}^{\mathrm{asym}}(A, w) \cap \mathcal{P}_{\mathrm{univ}}^{\mathrm{asym}}(A', w) = \emptyset$** on $C_4 + (2 \to 3), w = [2, 4, 7, 6]$! **6C:** Unconditional All-Reflexive BCCT Endomorphism $(A \cup R_1 \cdot B_0,\ (R_2 \cdot A) \setminus D_2(A)) \in \mathrm{Ext}(A, B_0)$. | 1-line Farkas separation `4 * row_A(1_{E_asym}) + 7 * row_{A'}(1_{E_compat}) = [1, 3, 2, 2] > 0` proves any general $|D_1|$-induction MUST transport $p$ across $(u, v)$; 9-step compatibility proof verified on 160/160 random digon pairs (`CHECK 6`). |

---

## 0. Preliminaries & Exact Wave-3 Alignment

Let $V$ be a finite nonempty type ($n = |V|$), $A : V \to V \to \mathrm{Prop}$ a reflexive relation ($\forall v,\ A(v, v)$), and $w : V \to \mathbb{R}_{\ge 0}$. Partition the ordered distinct pairs $(u, v)$ ($u \neq v$) into four disjoint sets:
- **Digons:** $D_2(A) := \{(u, v) : u \neq v \land A(u, v) \land A(v, u)\}$;
- **Asymmetric arcs:** $E_{\mathrm{asym}}(A) := \{(u, v) : A(u, v) \land \neg A(v, u)\}$ (automatically $u \neq v$ by reflexivity);
- **Reverse asymmetric arcs:** $E_{\mathrm{asym}}(A)^T := \{(u, v) : \neg A(u, v) \land A(v, u)\}$;
- **Symmetric non-edges:** $E_{\mathrm{sym}}(A) := \{(u, v) : u \neq v \land \neg A(u, v) \land \neg A(v, u)\}$.

Recall from `UniversalCoupledCFZ.lean`:
- $E_{\mathrm{compat}}(A) = E_{\mathrm{asym}}(A) \sqcup E_{\mathrm{sym}}(A)$, $N_{\mathrm{non}}(A) = E_{\mathrm{asym}}(A)^T \sqcup E_{\mathrm{sym}}(A)$;
- $\Gamma^A_{i, k} = \{e = (a, b) \in E_{\mathrm{compat}}(A) : (A(i, a) \land b = k) \lor (a = i \land A(b, k))\}$ for $(i, k) \in N_{\mathrm{non}}(A)$;
- $\operatorname{univCFZRow}(A, w, z, i) = \sum_{(i, j) \in E_{\mathrm{compat}}} w_j z(i, j) - \sum_{(i, k) \in N_{\mathrm{non}}} w_k \max(\{0\} \cup \{z(e) : e \in \Gamma^A_{i, k}\})$.

**Definition (`AsymDomUnivCFZ A w`, aligned with `ageb_only` in `w3_m1_red_sharp_boundary.py`):**
$$\operatorname{AsymDomUnivCFZ}(A, w) :\iff \forall z : V \times V \to [0, 1],\ \bigl(\forall e \in E_{\mathrm{asym}}(A),\ z(e) = 1\bigr) \implies \exists i \in V,\ \operatorname{univCFZRow}(A, w, z, i) \le 0.$$

Define the canonical asymmetric partition of $N_{\mathrm{non}}(A)$:
- $N^+_{\mathrm{asym}}(i) := \{j \in V : (i, j) \in E_{\mathrm{asym}}(A)\}$, $N^-_{\mathrm{asym}}(i) := \{j \in V : (j, i) \in E_{\mathrm{asym}}(A)\}$;
- $C_{\mathrm{asym}}(A) := \{(i, k) \in N_{\mathrm{non}}(A) : \Gamma^A_{i, k} \cap E_{\mathrm{asym}}(A) \neq \emptyset\}$, $C_{\mathrm{asym}}(i) := \{k : (i, k) \in C_{\mathrm{asym}}(A)\}$;
- $U_{\mathrm{asym}}(A) := N_{\mathrm{non}}(A) \setminus C_{\mathrm{asym}}(A)$, $U_{\mathrm{asym}}(i) := \{k : (i, k) \in U_{\mathrm{asym}}(A)\}$;
- $\Gamma^{\mathrm{sym}}_{i, k} := \Gamma^A_{i, k} \cap E_{\mathrm{sym}}(A)$ (which equals $\Gamma^A_{i, k}$ for every $(i, k) \in U_{\mathrm{asym}}(A)$);
- $B_0(A) := \Delta \cup E_{\mathrm{asym}}(A)$ (unconditionally compatible with $A$: $A(u, v) \land B_0(v, u) \implies u = v$).

Notice the exact relational identity:
$$C_{\mathrm{asym}}(A) = \bigl((A \cdot B_0) \cup (B_0 \cdot A)\bigr) \setminus A, \qquad \operatorname{cfzRow}(A, B_0, w, i) = w\bigl(N^+_{\mathrm{asym}}(i)\bigr) - w\bigl(C_{\mathrm{asym}}(i)\bigr) =: c_i(A, w),$$
because digons cancel identically: $w(A^\circ(i)) + w(B_0^\circ(i)) - w((A \cdot B_0 \cup B_0 \cdot A)^\circ(i)) = (w(D_2(i)) + w(N^+_{\mathrm{asym}}(i))) + w(N^+_{\mathrm{asym}}(i)) - (w(D_2(i)) + w(N^+_{\mathrm{asym}}(i)) + w(C_{\mathrm{asym}}(i))) = w(N^+_{\mathrm{asym}}(i)) - w(C_{\mathrm{asym}}(i))$.

---

## 1. Theorem 1 — Exact Dual Polytope $\mathcal{P}_{\mathrm{univ}}^{\mathrm{asym}}(A, w)$, 1-Homogeneity, Transpose-Weight Duality, All-$q$ Bridge, & Kakutani Fixed Point

### Lemma 1.1 (Exact Simplified Payoff Formula)
For every $z : V \times V \to [0, 1]$ with $z|_{E_{\mathrm{asym}}(A)} \equiv 1$ and every $i \in V$:
$$\operatorname{univCFZRow}(A, w, z, i) = w\bigl(N^+_{\mathrm{asym}}(i)\bigr) - w\bigl(C_{\mathrm{asym}}(i)\bigr) + \sum_{j : (i, j) \in E_{\mathrm{sym}}(A)} w_j z(i, j) - \sum_{k \in U_{\mathrm{asym}}(i)} w_k \max\bigl(\{0\} \cup \{z(e) : e \in \Gamma^{\mathrm{sym}}_{i, k}\}\bigr).$$
**Proof.** Split `compatEdges A i` $= N^+_{\mathrm{asym}}(i) \sqcup \{j : (i, j) \in E_{\mathrm{sym}}(A)\}$ and $\{k : \neg A(i, k)\} = C_{\mathrm{asym}}(i) \sqcup U_{\mathrm{asym}}(i)$. On $N^+_{\mathrm{asym}}(i)$, $z(i, j) = 1$. On $C_{\mathrm{asym}}(i)$, some $e_0 \in \Gamma^A_{i, k} \cap E_{\mathrm{asym}}(A)$ satisfies $z(e_0) = 1$, while $z \le 1$ everywhere, forcing $\sup'_{\Gamma^A_{i, k}} z = 1$. On $U_{\mathrm{asym}}(i)$, $\Gamma^A_{i, k} = \Gamma^{\mathrm{sym}}_{i, k}$. $\square$

### Lemma 1.2 (1-Homogeneous Cone Equivalence)
$\operatorname{AsymDomUnivCFZ}(A, w)$ holds **iff** for every $z : V \times V \to \mathbb{R}_{\ge 0}$ satisfying $\exists M \ge 0,\ (\forall e \in E_{\mathrm{asym}}(A),\ z(e) = M) \land (\forall e \in E_{\mathrm{sym}}(A),\ z(e) \le M)$, there exists $i \in V$ with $\operatorname{univCFZRow}(A, w, z, i) \le 0$.
**Proof.** $(\Leftarrow)$ Set $M = 1$. $(\Rightarrow)$ If $M = 0$, $z \equiv 0$ on $E_{\mathrm{compat}}(A)$, giving $\operatorname{univCFZRow} = 0$. If $M > 0$, define $z'(e) := \min(z(e)/M, 1)$ (equal to $z(e)/M$ on $E_{\mathrm{compat}}(A)$); applying `AsymDomUnivCFZ` to $z'$ and scaling by $M > 0$ via `univCFZRow_homog` completes the proof. $\square$

### Theorem 1.3 (Exact Dual Polytope `AsymDomHallFlowCert` & Global-Pool Biclique Equivalence)
Define an **`AsymDomHallFlowCert A w p`** to be a pair $(f, u)$ with $f : (V \times V) \times (V \times V) \to \mathbb{R}_{\ge 0}$ and $u : (V \times V) \to \mathbb{R}_{\ge 0}$ satisfying:
1. **(S$_{\mathrm{sym}}$ — Supply on $U_{\mathrm{asym}}$):** $\forall (i, k) \in U_{\mathrm{asym}}(A),\quad \sum_{e \in \Gamma^{\mathrm{sym}}_{i, k}} f((i, k), e) \le p_i w_k$;
2. **(D$_{\mathrm{sym}}$ — Demand + overflow on $E_{\mathrm{sym}}$):** $\forall e = (a, b) \in E_{\mathrm{sym}}(A),\quad p_a w_b \le u(a, b) + \sum_{(i, k) \in U_{\mathrm{asym}}(A) : e \in \Gamma^{\mathrm{sym}}_{i, k}} f((i, k), e)$;
3. **(Pool — Global Asymmetric-Pool Balance):**
   $$\sum_{(a, b) \in E_{\mathrm{asym}}(A)} p_a w_b + \sum_{e \in E_{\mathrm{sym}}(A)} u(e) \;\le\; \sum_{(i, k) \in C_{\mathrm{asym}}(A)} p_i w_k.$$

Let $\mathcal{P}_{\mathrm{univ}}^{\mathrm{asym}}(A, w) := \{p \in \Delta(V) : \mathrm{Nonempty}(\mathrm{AsymDomHallFlowCert}\ A\ w\ p)\}$. Then the following are **equivalent**:
1. $\operatorname{AsymDomUnivCFZ}(A, w)$;
2. $\mathcal{P}_{\mathrm{univ}}^{\mathrm{asym}}(A, w) \neq \emptyset$;
3. $\exists p \in \Delta(V),\ \forall B \in \mathcal{B}_{\mathrm{asym}}(A),\ \sum_{i \in V} p_i \operatorname{cfzRow}(A, B, w, i) \le 0$, where $\mathcal{B}_{\mathrm{asym}}(A) := \{B \in \mathcal{B}(A) : E_{\mathrm{asym}}(A) \subseteq B\}$;
4. $\exists p \in \Delta(V)$ admitting a standard nonnegative bipartite Hall flow $\tilde{f}$ on the **global-pool bipartite graph** $G_{\mathrm{asym}}(A) := \bigl(N_{\mathrm{non}}(A),\ E_{\mathrm{compat}}(A),\ (C_{\mathrm{asym}}(A) \times E_{\mathrm{compat}}(A)) \cup \Gamma^{\mathrm{sym}}\bigr)$ with supplies $p_i w_k$ and demands $p_a w_b$.

**Proof.**
- **$(2) \implies (1)$ (5-line pure algebra, ZERO LP duality!):** Given $(f, u) : \mathrm{AsymDomHallFlowCert}\ A\ w\ p$ ($p \in \Delta(V)$) and any $z \in [0, 1]^{V \times V}$ with $z|_{E_{\mathrm{asym}}} \equiv 1$:
  $$\sum_{i \in V} p_i \operatorname{univCFZRow}(A, w, z, i) = \sum_{(a,b) \in E_{\mathrm{asym}}} p_a w_b - \sum_{(i,k) \in C_{\mathrm{asym}}} p_i w_k + \sum_{e=(a,b) \in E_{\mathrm{sym}}} p_a w_b z_e - \sum_{(i,k) \in U_{\mathrm{asym}}} p_i w_k \max_{\Gamma^{\mathrm{sym}}_{i,k}} z$$
  $$\stackrel{\text{(D}_{\mathrm{sym}}\text{)}, z_e \in [0,1]}{\le} \underbrace{\Bigl(\sum_{E_{\mathrm{asym}}} p_a w_b + \sum_{E_{\mathrm{sym}}} u_e - \sum_{C_{\mathrm{asym}}} p_i w_k\Bigr)}_{\le 0\text{ by (Pool)}} + \sum_{(i,k) \in U_{\mathrm{asym}}} \sum_{e \in \Gamma^{\mathrm{sym}}_{i,k}} f((i,k), e)\underbrace{\Bigl(z_e - \max_{\Gamma^{\mathrm{sym}}_{i,k}} z\Bigr)}_{\le 0} \le 0.$$
  Since $p \in \Delta(V)$, some $i \in V$ has $\operatorname{univCFZRow}(A, w, z, i) \le 0$.
- **$(1) \implies (2)$:** The primal LP $\mu_{\mathrm{univ}}^{\mathrm{asym}}(A, w) := \max \{t : z \in [0, 1]^{E_{\mathrm{sym}}},\ y_{ik} \ge \max(0, z_e)\ (e \in \Gamma^{\mathrm{sym}}_{ik}),\ t \le c_i(A, w) + \sum_{E_{\mathrm{sym}}} w_j z_{ij} - \sum_{U_{\mathrm{asym}}} w_k y_{ik}\}$ is feasible ($z = 0, y = 0, t = \min_i c_i(A, w)$) and bounded. By LP Strong Duality, its dual minimum $\min_{p \in \Delta(V),\, f \ge 0,\, u \ge 0} \{\sum_{E_{\mathrm{asym}}} p_a w_b - \sum_{C_{\mathrm{asym}}} p_i w_k + \sum_{E_{\mathrm{sym}}} u_e : \text{(S}_{\mathrm{sym}}\text{)},\ \text{(D}_{\mathrm{sym}}\text{)}\}$ equals $\mu_{\mathrm{univ}}^{\mathrm{asym}}(A, w) \le 0$, giving (Pool).
- **$(2) \iff (3)$:** For fixed $p \in \Delta(V)$, by Max-Flow Min-Cut on $(U_{\mathrm{asym}}, E_{\mathrm{sym}}, \Gamma^{\mathrm{sym}})$, $\min_{f, u} \sum_{E_{\mathrm{sym}}} u_e = \max_{S \subseteq E_{\mathrm{sym}}} (\sum_{(a,b)\in S} p_a w_b - \sum_{(i,k) \in N_{\Gamma^{\mathrm{sym}}}(S)} p_i w_k)$. Adding $\sum_{E_{\mathrm{asym}}} p_a w_b - \sum_{C_{\mathrm{asym}}} p_i w_k$ and identifying $S \leftrightarrow B_S := \Delta \cup E_{\mathrm{asym}}(A) \cup S \in \mathcal{B}_{\mathrm{asym}}(A)$ gives $\max_{B \in \mathcal{B}_{\mathrm{asym}}(A)} \sum_i p_i \operatorname{cfzRow}(A, B, w, i) \le 0$.
- **$(2) \iff (4)$:** Restricting $\tilde{f}$ to $U_{\mathrm{asym}} \times E_{\mathrm{sym}}$ and setting $u_e := \sum_{(i,k) \in C_{\mathrm{asym}}} \tilde{f}((i,k), e)$ gives $(4) \implies (2)$; conversely, setting $\tilde{f}((i,k), e) := \frac{p_i w_k}{S_{\mathrm{pool}}} \cdot (p_a w_b \text{ if } e \in E_{\mathrm{asym}} \text{ else } u_e)$ (or $0$ if $S_{\mathrm{pool}} = \sum_{C_{\mathrm{asym}}} p_i w_k = 0$) gives $(2) \implies (4)$. $\square$

### Theorem 1.4 (Exact Transpose-Weight Duality)
For **every** finite reflexive $A$ on $V$ and **every** $w, p : V \to \mathbb{R}_{\ge 0}$:
$$\mathrm{Nonempty}(\mathrm{AsymDomHallFlowCert}\ A\ w\ p) \quad \Longleftrightarrow \quad \mathrm{Nonempty}(\mathrm{AsymDomHallFlowCert}\ A^T\ p\ w).$$
In particular, for $(p, w) \in \Delta(V) \times \Delta(V)$, $p \in \mathcal{P}_{\mathrm{univ}}^{\mathrm{asym}}(A, w) \iff w \in \mathcal{P}_{\mathrm{univ}}^{\mathrm{asym}}(A^T, p)$.

**Proof.** The involution $\tau(a, b) = (b, a)$ maps $E_{\mathrm{asym}}(A) \xrightarrow{\sim} E_{\mathrm{asym}}(A^T)$, $E_{\mathrm{sym}}(A) \xrightarrow{\sim} E_{\mathrm{sym}}(A^T)$, $N_{\mathrm{non}}(A) \xrightarrow{\sim} N_{\mathrm{non}}(A^T)$, and $\Gamma^A_{i, k} \xrightarrow{\sim} \Gamma^{A^T}_{k, i}$ (swapping Type 1 $\leftrightarrow$ Type 2 while preserving Type 0). Therefore $C_{\mathrm{asym}}(A) \xrightarrow{\sim} C_{\mathrm{asym}}(A^T)$, $U_{\mathrm{asym}}(A) \xrightarrow{\sim} U_{\mathrm{asym}}(A^T)$, and $\Gamma^{\mathrm{sym}, A}_{i, k} \xrightarrow{\sim} \Gamma^{\mathrm{sym}, A^T}_{k, i}$. Setting $f^{\mathrm{op}}((k, i), (b, a)) := f((i, k), (a, b))$ and $u^{\mathrm{op}}(b, a) := u(a, b)$ preserves (S$_{\mathrm{sym}}$), (D$_{\mathrm{sym}}$), and (Pool) identically since $p_a w_b = w_b p_a$ and $p_i w_k = w_k p_i$. $\square$

### Theorem 1.5 (All-$q$ Master Reduction for `AsymDomUnivCFZ`)
For **every** $q \ge 2$, **every** finite reflexive $A$ with girth $> q$ (`IsCompat A (relPow A (q - 1))`), **every** $w : V \to \mathbb{R}_{\ge 0}$, and **every** $\alpha \in \Delta_{q-1}$: the nested-chain test vector $z^{(\alpha)}(u, v) := \sum_{j=1}^{q-1} \alpha_j \mathbf{1}_{A^j}(u, v)$ satisfies $0 \le z^{(\alpha)} \le 1$ AND $z^{(\alpha)}(a, b) = 1$ for every $(a, b) \in E_{\mathrm{asym}}(A)$ (since $E_{\mathrm{asym}}(A) \subseteq A = A^1 \subseteq A^j$ for all $j \ge 1$ and $\sum_{j=1}^{q-1} \alpha_j = 1$). Therefore, by Wave-3 Theorem 0 (`univCFZRow_nested_chain_eq`),
$$\operatorname{AsymDomUnivCFZ}(A, w) \implies \text{Real-Weighted }\mathrm{SNC}_q(\alpha),\ \text{Real-Weighted }\mathrm{SNC}_q,\ \text{and Real-Weighted }\mathrm{CH}(q)\quad (\forall q \ge 2)!$$

### Corollary 1.6 (Kakutani Self-Dual Fixed Point)
If $A$ satisfies $\operatorname{AsymDomUnivCFZ}(A, w)$ for all $w \in \Delta(V)$, then the set-valued map $\Phi : \Delta(V) \rightrightarrows \Delta(V)$, $\Phi(w) := \mathcal{P}_{\mathrm{univ}}^{\mathrm{asym}}(A, w)$, has nonempty compact convex values and a closed graph (defined by finitely many bilinear inequalities $\sum_i p_i \operatorname{cfzRow}(A, B, w, i) \le 0$ for $B \in \mathcal{B}_{\mathrm{asym}}(A)$). By Kakutani's Fixed Point Theorem, there exists a **self-dual fixed point** $p^* \in \mathcal{P}_{\mathrm{univ}}^{\mathrm{asym}}(A, p^*) = \mathcal{P}_{\mathrm{univ}}^{\mathrm{asym}}(A^T, p^*)$ (in particular satisfying $\sum_{E_{\mathrm{asym}}} p^*_a p^*_b \le \sum_{C_{\mathrm{asym}}} p^*_i p^*_k$). $\square$

---

## 2. Theorem 2 (FLAGSHIP #1) — Unconditional All-Order Semicomplete Closure (Tournaments + Arbitrary Digons) & Exact One-Sided Sharpness

### Theorem 2A (Real-Weighted Semicomplete Closure of `AsymDomUnivCFZ`)
Let $V$ be finite nonempty, $A$ a **semicomplete** reflexive relation on $V$ ($\forall u, v \in V,\ A(u, v) \lor A(v, u)$, equivalently $E_{\mathrm{sym}}(A) = \emptyset$: arbitrary tournaments + arbitrary digons!), and $w : V \to \mathbb{R}_{\ge 0}$. Then:
1. There exists a vertex $v^* \in V$ such that
   $$w\bigl(N^+_{\mathrm{asym}}(v^*)\bigr) \;\le\; w\bigl(C_{\mathrm{asym}}(v^*)\bigr).$$
2. Consequently, $(f \equiv 0,\ u \equiv 0)$ is an exact single-vertex `AsymDomHallFlowCert A w (e_{v^*})`, and **`AsymDomUnivCFZ(A, w)` holds UNCONDITIONALLY for EVERY finite real-weighted semicomplete digraph!**

**Complete Self-Contained Proof (Weighted Median Order with Digon Cancellation — Zero Topology, Zero LP!):**
1. **Step 1 (5-Line Topology-Free $\varepsilon$-Reduction to $w > 0$):**
   Assume the theorem holds for strictly positive weights. Given $w : V \to \mathbb{R}_{\ge 0}$, suppose for contradiction $d_i := w(N^+_{\mathrm{asym}}(i)) - w(C_{\mathrm{asym}}(i)) > 0$ for all $i \in V$. Let $\delta := \min_{i \in V} d_i > 0$ and $\varepsilon := \frac{\delta}{2(|V| + 1)} > 0$. Applying the strictly positive case to $w'(v) := w(v) + \varepsilon > 0$ yields $v^* \in V$ with $w'(N^+_{\mathrm{asym}}(v^*)) \le w'(C_{\mathrm{asym}}(v^*))$, whence
   $$\delta \le d_{v^*} \le \varepsilon\bigl(|C_{\mathrm{asym}}(v^*)| - |N^+_{\mathrm{asym}}(v^*)|\bigr) \le \varepsilon |V| = \frac{\delta |V|}{2(|V| + 1)} < \delta, \quad \text{contradiction!}$$
2. **Step 2 (Weighted Median Order & Interval Asymmetry Lemma $(\star)$):**
   Assume $w(v) > 0$ for all $v \in V$, and let $n = |V| \ge 1$. Among the finitely many bijections $\sigma : \mathrm{Fin}\ n \xrightarrow{\sim} V$, choose $\sigma$ maximizing
   $$F(\sigma) := \sum_{0 \le r < s < n} w(\sigma(r))\, w(\sigma(s))\, \mathbf{1}_{A(\sigma(r), \sigma(s))}.$$
   For any $0 \le r \le k < n$, moving $\sigma(k)$ to index $r$ (shifting $\sigma(r), \dots, \sigma(k-1)$ right by $1$) reverses the relative order of **precisely** the pairs $\{\sigma(t), \sigma(k)\}$ for $r \le t < k$, yielding
   $$0 \ge F(\sigma') - F(\sigma) = w(\sigma(k)) \sum_{t = r}^{k - 1} w(\sigma(t))\Bigl(\mathbf{1}_{A(\sigma(k), \sigma(t))} - \mathbf{1}_{A(\sigma(t), \sigma(k))}\Bigr).$$
   Dividing by $w(\sigma(k)) > 0$ and applying the exact 4-case truth-table identity (digons cancel identically: $1 - 1 = 0$!):
   $$\mathbf{1}_{A(x, y)} - \mathbf{1}_{A(y, x)} = \mathbf{1}_{E_{\mathrm{asym}}(x, y)} - \mathbf{1}_{E_{\mathrm{asym}}(y, x)}$$
   gives the **Interval Asymmetry Lemma $(\star)$** (valid for ALL reflexive digraphs $A$!):
   $$\forall 0 \le r \le k < n,\qquad \sum_{\substack{r \le t < k \\ (\sigma(k), \sigma(t)) \in E_{\mathrm{asym}}}} w(\sigma(t)) \;\le\; \sum_{\substack{r \le t < k \\ (\sigma(t), \sigma(k)) \in E_{\mathrm{asym}}}} w(\sigma(t)). \qquad (\star)$$
3. **Step 3 (Feed-Vertex Partition & Two Sharp Bad-Vertex Facts):**
   Set $v^* := \sigma(n - 1)$, $X := N^+_{\mathrm{asym}}(v^*)$, $G := C_{\mathrm{asym}}(v^*)$, and $B := \{u \in V : \neg A(v^*, u)\} \setminus G$.
   Because $A$ is semicomplete, $G \sqcup B = N^-_{\mathrm{asym}}(v^*)$, and for every $b \in B$:
   - **Fact 1 (uses $C_2$ + semicompleteness):** $\forall x \in X,\ (b, x) \in E_{\mathrm{asym}}(A)$. *(If $A(x, b)$, then $v^* \xrightarrow{E_{\mathrm{asym}}} x \xrightarrow{A} b$ puts $(v^*, x) \in \Gamma^A_{v^*, b} \cap E_{\mathrm{asym}}$, so $b \in G$, contradiction; thus $\neg A(x, b)$, and semicompleteness gives $A(b, x)$.)*
   - **Fact 2 (uses $C_1$, digon-aware!):** $\forall y \in V,\ (y, b) \in E_{\mathrm{asym}}(A) \implies y \in G \cup B$. *(If $A(v^*, y)$ — including $y = v^*$, $y \in X$, OR $y \in D_2(v^*)$! — then $v^* \xrightarrow{A} y \xrightarrow{E_{\mathrm{asym}}} b$ puts $(y, b) \in \Gamma^A_{v^*, b} \cap E_{\mathrm{asym}}$, so $b \in G$, contradiction; hence $\neg A(v^*, y)$, i.e. $y \in G \cup B$.)*
4. **Step 4 (6-Line Prefix Strong Induction):**
   Prove by strong induction on $k \in \{0, \dots, n - 1\}$:
   $$P(k) :\quad \bigl(k = n - 1 \lor \sigma(k) \in B\bigr) \implies \sum_{t < k,\ \sigma(t) \in X} w(\sigma(t)) \le \sum_{t < k,\ \sigma(t) \in G} w(\sigma(t)).$$
   Let $S_k := \{t < k : \sigma(t) \in B\}$.
   - If $S_k = \emptyset$, set $r := 0$; every $t \in [0, k)$ has $\sigma(t) \notin B$. Applying $(\star)$ to $(0, k)$ with Facts 1–2 (if $\sigma(k) \in B$) or directly (if $k = n - 1$) yields $\sum_{t < k, \sigma(t) \in X} w(\sigma(t)) \le \sum_{t < k, \sigma(t) \in G} w(\sigma(t))$.
   - If $S_k \neq \emptyset$, let $m := \max S_k < k$. By strong IH at $m$, $\sum_{t < m, \sigma(t) \in X} w(\sigma(t)) \le \sum_{t < m, \sigma(t) \in G} w(\sigma(t))$. At $t = m$, $\sigma(m) \in B$ is disjoint from $X \cup G$. On $[m + 1, k)$, no vertex lies in $B$, so $(\star)$ at $(m + 1, k)$ with Facts 1–2 yields $\sum_{m < t < k, \sigma(t) \in X} w(\sigma(t)) \le \sum_{m < t < k, \sigma(t) \in G} w(\sigma(t))$. Adding both bounds proves $P(k)$.
   Evaluating $P(n - 1)$ (since $v^* = \sigma(n - 1) \notin X \cup G$) gives $w(N^+_{\mathrm{asym}}(v^*)) = w(X) \le w(G) = w(C_{\mathrm{asym}}(v^*))$.
   Since $E_{\mathrm{sym}}(A) = \emptyset$, Lemma 1.1 yields $\operatorname{univCFZRow}(A, w, z, v^*) = w(N^+_{\mathrm{asym}}(v^*)) - w(C_{\mathrm{asym}}(v^*)) \le 0$ for every valid $z$. $\blacksquare$

### Theorem 2B (Exact One-Sided Sharpness Separation)
Neither one-sided half $C_1(i) := ((A \cdot B_0) \setminus A)(i)$ nor $C_2(i) := ((B_0 \cdot A) \setminus A)(i)$ suffices alone in the presence of digons — even on **semicomplete** digraphs with strictly positive integer weights (all certified in `w4_m1b_blue_verify_exact.py`, `CHECK 2`):
- **$C_1$ fails on $n = 5$ reflexive+digons** (`REFL_N5_C1_A`, $w = [5, 6, 5, 7, 2]$): $w(N^+_{\mathrm{asym}}(i)) - w(C_1(i)) \ge +1$ at all 5 vertices!
- **$C_1$ fails on $n = 6$ semicomplete+digons** (`SEMI_N6_C1_A`, $w = [30, 60, 40, 20, 1, 50]$): $w(N^+_{\mathrm{asym}}(i)) - w(C_1(i)) \ge +10$ at all 6 vertices!
- **$C_2$ fails on $n = 6$ semicomplete+digons** (`SEMI_N6_C2_A`, $w = [1, 40, 30, 70, 10, 50]$): $w(N^+_{\mathrm{asym}}(i)) - w(C_2(i)) \ge +9$ at all 6 vertices!
Yet their two-sided union $C_{\mathrm{asym}} = C_1 \cup C_2$ (used symmetrically by Facts 1 and 2 in Theorem 2A!) passes on all three (`v = 2: 60 ≤ 101`, `v = 4: 40 ≤ 80`).

---

## 3. Theorem 3 — All-Order Structural Reductions & Universal Independent-Set Blowup

### Theorem 3A ($A_{\mathrm{asym}}$-Out-Closed Reduction & Dual Certificate Lifting)
Let $S \subseteq V$ be nonempty with no asymmetric arc leaving $S$ ($\forall u \in S,\ \forall v \notin S,\ A(u, v) \implies A(v, u)$).
1. **Row Dominance:** For every $i \in S$ and every valid $z$ ($z|_{E_{\mathrm{asym}}(A)} \equiv 1$, $z \in [0, 1]$), $z|_S$ satisfies $z|_S|_{E_{\mathrm{asym}}(A|_S)} \equiv 1$, and by `UniversalCoupledCFZ.univCFZRow_le_induced_of_asymOutClosed`,
   $$\operatorname{univCFZRow}(A, w, z, i) \;\le\; \operatorname{univCFZRow}(A|_S, w|_S, z|_S, i).$$
   Thus $\operatorname{AsymDomUnivCFZ}(A|_S, w|_S) \implies \operatorname{AsymDomUnivCFZ}(A, w)$ (closing asymmetric sinks, symmetric relations, preorders, acyclic-$A_{\mathrm{asym}}$ + digons, and reducing minimal CEs to strongly connected $A_{\mathrm{asym}}$).
2. **Constructive Dual Lifting:** Any `AsymDomHallFlowCert (A|_S) (w|_S) p_S` lifts directly to `AsymDomHallFlowCert A w p` (extending $p$ by $0$ outside $S$):
   - Any intra-$S$ flow $f_S((i, k), e)$ stays in $f((i, k), e)$ if $(i, k) \in U_{\mathrm{asym}}(A)$, or is routed directly into $u(e)$ if an external bridge moved $(i, k)$ from $U_{\mathrm{asym}}(A|_S)$ into $C_{\mathrm{asym}}(A)$ (which simultaneously adds $+p_i w_k \ge \sum_e f_S((i, k), e)$ to the global pool!).
   - Any external pair $(i, j) \in S \times (V \setminus S)$ in $E_{\mathrm{compat}}(A)$ lies in $E_{\mathrm{sym}}(A)$ (by out-closedness!): if $(i, j) \in C_{\mathrm{asym}}(A)$ it cancels via $u(i, j) := p_i w_j$ against its own $+p_i w_j$ pool contribution; if $(i, j) \in U_{\mathrm{asym}}(A)$ it cancels via Type-0 self-match $f((i, j), (i, j)) := p_i w_j$. $\square$

### Theorem 3B (Exact Lexicographic Substitution / Prime Reduction)
Let $G = A[H_1, \dots, H_k]$ on $\Sigma_{i \in I} F_i$ with fiber weights $W_i := \sum_{x \in F_i} w(i, x)$.
1. **Exact Decomposition of $C_{\mathrm{asym}}$ and $U_{\mathrm{asym}}$:** For inter-fiber non-arcs ($i \neq k$), $((i, u), (k, v)) \in C_{\mathrm{asym}}(G) \iff (i, k) \in C_{\mathrm{asym}}(A)$ (no intra-fiber edge can bridge distinct fibers). For intra-fiber non-arcs ($a = b$), $\Gamma^G_{(a, u), (a, v)} = \Gamma^{H_a}_{u, v}$ (an inter-fiber edge $((a, u), (c, y)) \in E_{\mathrm{compat}}(G)$ has $\neg A(c, a)$, contradicting $G((c, y), (a, v)) \iff A(c, a)$; symmetrically for Type 2!), so $((a, u), (a, v)) \in C_{\mathrm{asym}}(G) \iff (u, v) \in C_{\mathrm{asym}}(H_a)$.
2. **Product Certificate $(P, F, U)$:** Given $(p_A, f_A, u_A)$ for $(A, W)$ and $(p^{(i)}, f^{(i)}, u^{(i)})$ for each $(H_i, w|_{F_i})$, define $P(i, x) := (p_A)_i p^{(i)}_x$, $\tilde{w}_i(x) := w(i, x)/W_i$ (if $W_i > 0$, else $0$), lift $F$ on $U_{\mathrm{asym}}(G) \times E_{\mathrm{sym}}(G)$ by the Wave-3 Theorem 3 intra/Type-0/Type-1/Type-2 formulas, and lift overflow $U$ on $E_{\mathrm{sym}}(G)$ by:
   - Intra-fiber: $U((a, x), (a, y)) := (p_A)_a\, u^{(a)}(x, y)$;
   - Inter-fiber: $U((a, x), (b, y)) := u_A(a, b)\, p^{(a)}_x\, \tilde{w}_b(y)$.
   Then $(P, F, U)$ satisfies (S$_{\mathrm{sym}}$), (D$_{\mathrm{sym}}$), and (Pool) for $(G, w)$ identically! Consequently, every minimal counterexample to `AsymDomUnivCFZ` is **prime (module-free)**. $\square$

### Theorem 3C (Universal Independent-Set Blowup: `unweighted ⇔ real-weighted` for ALL Reflexive Digraphs)
Let $A$ be **ANY** finite reflexive relation on $V$ (arbitrary digons, arbitrary non-edges!) and $w : V \to \mathbb{Z}_{>0}$. Let $G := A[\Delta_{w_1}, \dots, \Delta_{w_n}]$ replace each vertex $i$ by an independent set $\Delta_{w_i}$ of size $w_i$. Given any $z : V \times V \to [0, 1]$, define $z'((i, x), (j, y)) := z(i, j)$ for $i \neq j$ and $z'((i, x), (i, y)) := 0$ for $x \neq y$. Then:
1. **Exact `AsymDom` Compatibility:** Since $E_{\mathrm{asym}}(\Delta_{w_i}) = \emptyset$, $E_{\mathrm{asym}}(G) = \{((i, x), (j, y)) : i \neq j,\ (i, j) \in E_{\mathrm{asym}}(A)\}$. Thus $z|_{E_{\mathrm{asym}}(A)} \equiv 1 \implies z'|_{E_{\mathrm{asym}}(G)} \equiv 1$ (intra-fiber pairs lie in $E_{\mathrm{sym}}(G)$, so $z' = 0$ is legal!).
2. **Exact Row Identity:** For every $i \in V$ and $x \in \Delta_{w_i}$,
   $$\operatorname{univCFZRow}(G, \mathbf{1}, z', (i, x)) \;=\; \operatorname{univCFZRow}(A, w, z, i).$$
   *(Proof: Intra-fiber positive terms carry $z' = 0$; inter-fiber positive terms sum to $\sum_{(i, j) \in E_{\mathrm{compat}}(A)} w_j z(i, j)$. For inter-fiber non-arcs $((i, x), (k, v))$, $\Gamma^G_{(i, x), (k, v)}$ projects surjectively onto $\Gamma^A_{i, k}$, giving $\max z' = \max_{\Gamma^A_{i, k}} z$ summed over $w_k$ copies. For intra-fiber non-arcs $((i, x), (i, y))$ ($y \neq x$), as proved in Theorem 3B(1), $\Gamma^G_{(i, x), (i, y)}$ contains ONLY intra-fiber edges — even when $A$ has digons! — all carrying $z' = 0$, contributing $0$.)*
3. **Class Preservation & Equivalence:** Independent-set blowup preserves orientedness, directed girth $> q$ (every cycle in $G^\circ$ projects to a closed walk of identical length in $A^\circ$), bipartiteness, and $C_3$-freeness. Scaling rational weights and approximating real weights by $\mathbb{Q}_{>0}^n$ (by continuity of $\min_i \operatorname{univCFZRow}(A, w, z, i)$ in $w$) proves that **`unweighted ⇔ real-weighted` holds for BOTH `Oriented UniversalCoupledCFZ` and `AsymDomUnivCFZ`** (across all reflexive, oriented, girth-$> q$, and bipartite classes)! $\square$

### Theorem 3D (All Finite Vertex-Transitive Reflexive Digraphs + Invariant Digons)
Every finite vertex-transitive reflexive digraph $A$ (including non-Cayley $G/H$ and arbitrary $G$-invariant digons) satisfies `AsymDomUnivCFZ(A, w)` unconditionally with uniform $p = \frac{1}{|V|}\mathbf{1}$ and $u \equiv 0$, as an immediate corollary of Wave-3 Theorem 4 (`UniversalCoupledCFZ.vertexTransitive_universalCoupledCFZ`). $\square$

---

## 4. Theorem 4 (FLAGSHIP #2) — Unconditional All-Order Quasi-Transitive Closure (With Arbitrary Digons!)

A reflexive relation $A$ on $V$ is **quasi-transitive** if $\forall u, v, w \in V,\ A(u, v) \land A(v, w) \implies A(u, w) \lor A(w, u)$. Let $G := (V, E_{\mathrm{sym}}(A))$ be its undirected symmetric-non-edge graph.

### Lemma QT.1 (8-Line $E_{\mathrm{sym}}$-Component Modularity & Semicomplete Quotient)
Let $C_1, \dots, C_k$ be the connected components of $G = (V, E_{\mathrm{sym}}(A))$.
1. If $(x, x') \in E_{\mathrm{sym}}(A)$ and $y$ lies in a different component from $x$, then $A(x, y) \lor A(y, x)$ and $A(x', y) \lor A(y, x')$. If $A(x, y) \land A(y, x')$, quasi-transitivity yields $A(x, x') \lor A(x', x)$, contradicting $(x, x') \in E_{\mathrm{sym}}(A)$; symmetrically $\neg(A(x', y) \land A(y, x))$. Hence $A(x, y) \iff A(x', y)$ and $A(y, x) \iff A(y, x')$.
2. Inducting along $E_{\mathrm{sym}}$-paths in $C_i$ and $C_j$ ($i \neq j$), $A$ decomposes as the exact lexicographic substitution $A \cong H[A|_{C_1}, \dots, A|_{C_k}]$, where the quotient $H$ on $\{1, \dots, k\}$ is **semicomplete** ($\forall i \neq j,\ H(i, j) \lor H(j, i)$). $\square$

### Lemma QT.2 (Self-Contained 9-Step Proof of Bang-Jensen–Huang 1995: Strongly Connected $|V| \ge 2 \implies E_{\mathrm{sym}}(A)$ Disconnected)
Let $V$ be finite with $|V| \ge 2$, and let $A$ be reflexive, quasi-transitive, and **strongly connected** ($\forall u, v,\ A^*(u, v)$). Then $G = (V, E_{\mathrm{sym}}(A))$ is **NOT connected**.

**Complete Proof (Strong Induction on $n = |V| \ge 2$):**
Suppose for contradiction $G$ is connected.
1. **$n \ge 3$:** If $n = 2$ ($V = \{a, b\}$), strong connectivity forces $A(a, b) \land A(b, a)$, so $E_{\mathrm{sym}} = \emptyset$ and $G$ is disconnected.
2. **Non-cut vertex of connected $G$:** Fix $r \in V$ and choose $x \in V$ maximizing $\operatorname{dist}_G(r, x)$. Since $n \ge 2$, $x \neq r$, and every $u \in V \setminus \{x\}$ has a shortest $G$-path from $r$ avoiding $x$ (else $\operatorname{dist}_G(r, u) > \operatorname{dist}_G(r, x)$). Hence $G - x$ is connected!
3. **Apply strong IH to $D - x$:** Since $|V \setminus \{x\}| = n - 1 \ge 2$, $D - x$ is quasi-transitive, and $G - x$ is connected, $D - x$ is **NOT strongly connected**.
4. **SCC Condensation Poset $(\mathcal{S}, \prec)$ of $D - x$:** Let $\mathcal{S}$ be the set of SCCs of $D - x$ ($|\mathcal{S}| \ge 2$), and define $S \prec T :\iff S \neq T \land \exists a \in S, b \in T,\ A(a, b)$. Clearly $\prec$ is asymmetric (else $S, T$ merge into one SCC).
5. **4-Line All-or-Nothing Lemma (QT.2a):** If $S \prec T$ (say $A(a, b)$ with $a \in S, b \in T$), then NO arc goes $T \to S$.
   - Backward induction in $S$: if $u' \to u$ in $S$ and $A(u, b)$, quasi-transitivity on $u' \to u \to b$ gives $A(u', b) \lor A(b, u') \implies A(u', b)$. By strong connectivity of $S$, $\forall u \in S,\ A(u, b)$.
   - Forward induction in $T$: for any $u \in S$, if $v \to v'$ in $T$ and $A(u, v)$, quasi-transitivity gives $A(u, v') \lor A(v', u) \implies A(u, v')$. By strong connectivity of $T$, $\forall u \in S, \forall v \in T,\ A(u, v)$!
6. **Transitivity of $\prec$:** If $S_1 \prec S_2 \prec S_3$, then $S_1 \neq S_3$ and $S_3 \not\prec S_1$ (else $S_1, S_2, S_3$ merge into one SCC); picking $u \in S_1, v \in S_2, w \in S_3$ gives $A(u, v) \land A(v, w) \implies A(u, w) \lor A(w, u) \implies A(u, w)$, so $S_1 \prec S_3$. Thus $(\mathcal{S}, \prec)$ is a finite strict partial order with $|\mathcal{S}| \ge 2$.
7. **Complete Comparability $\mathcal{M}_{\min} \prec \mathcal{M}_{\max}$:** Let $\mathcal{M}_{\min}$ (source SCCs) and $\mathcal{M}_{\max}$ (sink SCCs) be the minimal and maximal elements of $(\mathcal{S}, \prec)$. Since $D$ is strongly connected and $x \notin S, T$: every $S \in \mathcal{M}_{\min}$ has some $s \in S$ with $A(x, s)$, and every $T \in \mathcal{M}_{\max}$ has some $t \in T$ with $A(t, x)$. For any $S \in \mathcal{M}_{\min}$ and $T \in \mathcal{M}_{\max}$ with $S \neq T$, quasi-transitivity on $t \to x \to s$ gives $A(t, s) \lor A(s, t)$; since $T \in \mathcal{M}_{\max}$, $\neg A(t, s)$, hence $A(s, t)$, so **$S \prec T$**!
8. **Disjointness $\mathcal{M}_{\min} \cap \mathcal{M}_{\max} = \emptyset$:** If $S \in \mathcal{M}_{\min} \cap \mathcal{M}_{\max}$, pick any $U \in \mathcal{S} \setminus \{S\}$ (as $|\mathcal{S}| \ge 2$) and choose $T \in \mathcal{M}_{\max}$ with $U \preceq T$. We cannot have $T = S$ (else $U \prec S$, contradicting $S \in \mathcal{M}_{\min}$), so $T \neq S$, whence Step 7 gives $S \prec T$, contradicting $S \in \mathcal{M}_{\max}$!
9. **Contradiction ($x$ is isolated in $G$):** Take ANY $u \in V \setminus \{x\}$ and let $U \in \mathcal{S}$ be its SCC. By Step 8, either $U \notin \mathcal{M}_{\min}$ or $U \notin \mathcal{M}_{\max}$:
   - If $U \notin \mathcal{M}_{\min}$: $\exists S \in \mathcal{M}_{\min},\ S \prec U$; pick $s \in S$ with $A(x, s)$; Step 5 gives $A(s, u)$; quasi-transitivity on $x \to s \to u$ gives $A(x, u) \lor A(u, x)$!
   - If $U \notin \mathcal{M}_{\max}$: $\exists T \in \mathcal{M}_{\max},\ U \prec T$; pick $t \in T$ with $A(t, x)$; Step 5 gives $A(u, t)$; quasi-transitivity on $u \to t \to x$ gives $A(u, x) \lor A(x, u)$!
   Thus $\neg E_{\mathrm{sym}}(A)(x, u)$ for EVERY $u \in V \setminus \{x\}$, making $x$ an isolated vertex of $G$, contradicting that $G$ is connected with $|V| \ge 2$. $\blacksquare$

### Theorem 4 (Unconditional All-Order Single-Vertex Quasi-Transitive Closure)
For **every** finite nonempty $V$, **every** reflexive quasi-transitive relation $A$ on $V$ (with arbitrary digons!), and **every** $w : V \to \mathbb{R}_{\ge 0}$, there exists a **single vertex** $v^* \in V$ such that:
1. $\forall z : V \times V \to [0, 1],\ (\forall e \in E_{\mathrm{asym}}(A),\ z(e) = 1) \implies \operatorname{univCFZRow}(A, w, z, v^*) \le 0$;
2. There exists an explicit single-vertex `AsymDomHallFlowCert A w (e_{v^*})`.

**Proof (Strong Induction on $|V|$):**
- **Base case $|V| = 1$:** Trivial ($p = e_{v_0}, f = 0, u = 0$).
- **Case 1 ($A$ not strongly connected):** Let $S \subsetneq V$ be a sink SCC of $A$ ($1 \le |S| < |V|$, no arc leaves $S$, hence $A_{\mathrm{asym}}$-out-closed). Since $A|_S$ is quasi-transitive, IH yields a single-vertex certificate at $v^* \in S$, which lifts directly to $A$ at $v^*$ by Theorem 3A!
- **Case 2 ($A$ strongly connected, $|V| \ge 2$):** By Lemmas QT.1 and QT.2, $A \cong H[A|_{C_1}, \dots, A|_{C_k}]$ with $k \ge 2$, $|C_i| < |V|$, and $H$ **semicomplete**. By **Theorem 2A** on $(H, W)$, $\exists i^* \in \{1, \dots, k\}$ with $W(N^+_{\mathrm{asym}, H}(i^*)) \le W(C_{\mathrm{asym}, H}(i^*))$. By IH on the quasi-transitive fiber $(A|_{C_{i^*}}, w|_{C_{i^*}})$, $\exists x^* \in C_{i^*}$ with a single-vertex certificate $(e_{x^*}, f^{(i^*)}, u^{(i^*)})$. Since $H$ has $E_{\mathrm{sym}}(H) = \emptyset$, by Theorem 3B (and directly by the 3-line row decomposition $\operatorname{univCFZRow}(A, w, z, x^*) \le (W(N^+_{\mathrm{asym}, H}(i^*)) - W(C_{\mathrm{asym}, H}(i^*))) + \operatorname{univCFZRow}(A|_{C_{i^*}}, w|_{C_{i^*}}, z|_{C_{i^*}}, x^*) \le 0$), $v^* := x^*$ certifies $(A, w)$ with single-vertex support! $\blacksquare$

---

## 5. Theorem 5 (FLAGSHIP #3) — Unconditional All-Order Closure of $\Delta^+(A_{\mathrm{asym}}) \le 1$ and $\Delta^-(A_{\mathrm{asym}}) \le 1$ (With Arbitrary Digons & Non-Edges!)

### Theorem 5 (All-Order Functional-Asymmetric + Arbitrary-Digon Single-Vertex Closure)
Let $V$ be finite nonempty, $A$ a reflexive relation on $V$ (allowing **arbitrary digons** and **arbitrary non-edges**!), and $w : V \to \mathbb{R}_{\ge 0}$. If **EITHER** $\forall i \in V,\ |N^+_{\mathrm{asym}}(i)| \le 1$ **OR** $\forall i \in V,\ |N^-_{\mathrm{asym}}(i)| \le 1$, then there exists a **single vertex** $r \in V$ admitting an explicit closed-form `AsymDomHallFlowCert A w (e_r)` (hence $\forall z \in [0, 1]$ with $z|_{E_{\mathrm{asym}}} \equiv 1,\ \operatorname{univCFZRow}(A, w, z, r) \le 0$).

**Complete Proof:**
1. **Reduction to $C_L$ + arbitrary chordal digons ($L \ge 3$):**
   - If $\Delta^+(A_{\mathrm{asym}}) \le 1$: if any vertex has $N^+_{\mathrm{asym}}(i) = \emptyset$, it is an asymmetric sink (done by Theorem 3A). Otherwise every vertex has a unique asymmetric out-neighbor $g(i) \neq i$; iterating $g$ reaches a directed cycle $C = (v_0 \to v_1 \to \dots \to v_{L-1} \to v_0)$ with $L \ge 3$ (no asymmetric 2-cycles!) that is $A_{\mathrm{asym}}$-out-closed.
   - If $\Delta^-(A_{\mathrm{asym}}) \le 1$: take any sink SCC $S$ of $A_{\mathrm{asym}}$. If $|S| = 1$, it is an asymmetric sink. If $|S| \ge 2$, every vertex in $S$ has $d^+_{A_{\mathrm{asym}}|_S}(u) \ge 1$ and $d^-_{A_{\mathrm{asym}}|_S}(u) \le 1$; summing over $S$ forces $d^+_{A_{\mathrm{asym}}|_S}(u) = d^-_{A_{\mathrm{asym}}|_S}(u) = 1$ identically, so $A_{\mathrm{asym}}|_S$ is a directed cycle $C_L$ ($L \ge 3$) that is $A_{\mathrm{asym}}$-out-closed!
   By Theorem 3A, it suffices to certify $A|_C$ on $\mathrm{Fin}\ L$ with $E_{\mathrm{asym}}(A|_C) = \{(t, t + 1 \bmod L)\}$ and arbitrary chordal digons.
2. **6-Line Primal Telescoping Proof at the Predecessor $r$ of $w_{\min}$:**
   Choose $r \in \mathrm{Fin}\ L$ with $w(r + 1) = w_{\min} := \min_{t} w(t)$, and cyclically relabel so $r = 0$, $w_1 = w_{\min}$, and $L - 1$ is the unique asymmetric in-neighbor of $0$.
   Let $p := \max \{j \in \{1, \dots, L - 2\} : A(0, j)\}$ (nonempty since $A(0, 1)$ holds!) and set $a := p + 1 \in \{2, \dots, L - 1\}$. Then $A(0, a - 1)$ holds and $\neg A(0, j)$ for all $j \in I := \{a, a + 1, \dots, L - 1\}$.
   Note `compatEdges A 0` $= \{1\} \sqcup (N_{\mathrm{non}}(0) \setminus \{L - 1\})$. Split $N_{\mathrm{non}}(0) = J \sqcup I$ where $J := N_{\mathrm{non}}(0) \setminus I \subseteq \{2, \dots, a - 2\}$:
   - On $J$: every $k \in J$ lies in $E_{\mathrm{sym}}(0)$, so Type-0 self-match $(0, k) \in \Gamma^A_{0, k}$ gives $w_k z(0, k) - w_k y_{0, k} \le 0$.
   - On $I$ ($m := L - a \ge 1$): set $s_0 := 1$, $s_j := z(0, a + j - 1) \in [0, 1]$ ($1 \le j \le m - 1$), $s_m := 0$.
     - Since $A(0, a - 1)$ and $(a - 1, a) \in E_{\mathrm{asym}}$, $(0, a) \in C_{\mathrm{asym}}(0) \implies y_{0, a} = 1 = \max(s_0, s_1)$.
     - For $2 \le j \le m - 1$, both $(0, a + j - 2)$ (Type-1 via $A(a + j - 2, a + j - 1)$) and $(0, a + j - 1)$ (Type-0) lie in $\Gamma^A_{0, a + j - 1}$, so $y_{0, a + j - 1} \ge \max(s_{j - 1}, s_j)$.
     - For $j = m$ ($a + m - 1 = L - 1$): if $m = 1$, $y_{0, L-1} = 1 = \max(1, 0)$; if $m \ge 2$, $(0, L - 2) \in \Gamma^A_{0, L - 1}$ gives $y_{0, L - 1} \ge s_{m - 1} = \max(s_{m - 1}, 0)$.
   - Since $s_j - \max(s_{j - 1}, s_j) \le 0$, $w_{a + j - 1} \ge w_{\min} \ge 0$, and $\max(s_{j - 1}, s_j) \ge s_{j - 1}$:
     $$\operatorname{univCFZRow}(A, w, z, 0) \le w_{\min} + \sum_{j = 1}^m w_{a + j - 1}\bigl(s_j - \max(s_{j - 1}, s_j)\bigr) \le w_{\min} + w_{\min} \sum_{j = 1}^m (s_j - s_{j - 1}) = w_{\min} - w_{\min} = 0.$$
3. **Explicit Closed-Form Dual Certificate `(e_0, f, u)`:**
   Define the routing operator $\operatorname{route}(ik, e, \mathrm{val})$: add $\mathrm{val}$ to $f(ik, e)$ if $ik \in U_{\mathrm{asym}}(0)$, or to global-pool overflow $u(e)$ if $ik \in C_{\mathrm{asym}}(0)$ (which handles any chordal digon $1 \leftrightarrow k$ moving $(0, k)$ into $C_{\mathrm{asym}}(0)$!).
   - For $k \in J$: $\operatorname{route}((0, k), (0, k), w_k)$.
   - On $I$ (when $a < L - 1$): add $w_a - w_{\min} \ge 0$ to $u(0, a)$; for $t \in \{a, \dots, L - 2\}$, $\operatorname{route}((0, t + 1), (0, t), w_{\min})$; for $t \in \{a + 1, \dots, L - 2\}$, $\operatorname{route}((0, t), (0, t), w_t - w_{\min})$.
   Every $(0, k) \in U_{\mathrm{asym}}$ has outflow $\le w_k$, every $(0, k) \in E_{\mathrm{sym}}$ has inflow $+ u = w_k$, and every $(0, k) \in C_{\mathrm{asym}}$ receives outflow into $u$ at most $w_k$ (except $(0, a)$ which uses $w_a - w_{\min}$, leaving exact surplus $+w_{\min}$ to pay for $N^+_{\mathrm{asym}}(0) = \{1\}$ of weight $w_{\min}$!). $\blacksquare$

*Remark:* Theorem 5 universally explains why `CE5` ($n = 5$, $C_5$ + 2 digons, $\Delta^+ = \Delta^- = 1$) broke full `UniversalCoupledCFZ` (`+1/2 > 0`) yet passes `AsymDomUnivCFZ` with single-vertex support (`r = 1`, balance `-3`, and `v = 3`, balance `-4`)!

---

## 6. Theorem 6 — Exact Separations, Sharp $n = 4$ Digon-Symmetrization Polytope No-Go, & All-Reflexive Residual Endomorphism

### Theorem 6A (Exact Separations: `AsymDomUnivCFZ` vs. Full `UniversalCoupledCFZ` & Support Collapse)
All certified to exact rationals in `w4_m1b_blue_certs.json` and `w4_m1b_blue_verify_exact.py` (`CHECK 1` & `CHECK 6`):

| Benchmark | Weights $w$ | Full `UniversalCoupledCFZ` | `AsymDomUnivCFZ` Exact Certificate | Exact Pool Balance |
|---|---|---|---|---|
| **`CE5`** ($n=5$, 2 digons) | `[4, 5, 6, 7, 9]` | **FAILS** (`+1/2 > 0`, $K=2$) | **PASSES (`1v`: $p = e_3$, $|f|=0, |u|=1$)** & Thm 5 (`p = e_1`) | `-4` (and `-3`) |
| **`CE5`** ($n=5$, 2 digons) | `[1, 2, 3, 4, 6]` | **FAILS** (`+1/5 > 0`, $K=5$) | **PASSES (`1v`: $p = e_3$, $|f|=0, |u|=1$)** | `-4` |
| **`Q6_delboth`** ($n=6$, 3 digons) | `[2, 5, 3, 3, 5, 4]` | **FAILS** (`+1/2 > 0`, $K=2$) | **PASSES (`1v`: $p = e_2$, $|f|=1, |u|=1$)** | `-2` |
| **`CE7`** ($n=7$, 4 digons) | `[2, 1, 3, 5, 5, 7, 9]` | **FAILS** (`+1/2 > 0`, $K=2$) | **PASSES (`1v`: $p = e_5$, $|f|=0, |u|=2$)** | `-3` |
| **`obs6^op`** ($n=6$ tourn.) | `[14, 9, 4, 3, 11, 4]` | Needs $k_{\min} = 4$ support | **PASSES (`1v`: $p = e_5$, $|f|=0, |u|=0$)** (Theorem 2A!) | `-7` |
| **`G6_bip`** ($n=6$ bip. tourn.) | `[3, 3, 3, 1, 1, 1]` | Needs $k_{\min} = 4$ support | **ALL 6 `1v` FAIL (`+1`); PASSES `2v`: $p = \frac{1}{2}(e_0 + e_5)$** | `-1` |
| **`G8_marc`** ($n=8$, $C_3$-free) | `[13,20,20,4,1,1,11,11]` | Tight $k=4$ saddle (`0`) | **PASSES (`3v`: $p = [0,247,0,0,0,0,91,161]/499$)** | `-1251/499` |

*(Note on `G6_bip`: `G6_bip` is a semicomplete bipartite tournament! Single-vertex $p = e_i$ fails at $i \in \{0, 1, 2\}$ under $z \equiv 1$ (`+1`) and at $i \in \{3, 4, 5\}$ under $z = \mathbf{1}_{E_{\mathrm{asym}}}$ (`+1`), proving that semicomplete bipartite digraphs strictly require $|p| \ge 2$ even under `AsymDomUnivCFZ`.)*

### Theorem 6B (Sharp $n = 4$ Digon-Symmetrization Polytope No-Go Theorem)
Consider digon-symmetrization $A \mapsto A' := A \cup \{(v, u)\}$ for an asymmetric arc $(u, v) \in E_{\mathrm{asym}}(A)$:
1. **Exact $n \le 3$ Positive Intersection:** For every reflexive $A$ on $|V| \le 3$, every $(u, v) \in E_{\mathrm{asym}}(A)$, and every $w \ge 0$, $\mathcal{P}_{\mathrm{univ}}^{\mathrm{asym}}(A, w) \cap \mathcal{P}_{\mathrm{univ}}^{\mathrm{asym}}(A', w) \neq \emptyset$. *(Proof: Reduction to SC $A_{\mathrm{asym}}$ leaves only $C_3$ ($0 \to 1 \to 2 \to 0$) with $(u, v) = (0, 1)$. On $C_3$, $c = [w_1 - w_2, w_2 - w_0, w_0 - w_1]$; on $C_3 \cup \{(1, 0)\}$, $c' = [-w_2, +w_2, w_0 - w_1]$. If $w_0 \le w_1$ then $e_2 \in \mathcal{P}(A) \cap \mathcal{P}(A')$; if $w_0 > w_1$ then $\frac{1}{2}(e_0 + e_1) \in \mathcal{P}(A) \cap \mathcal{P}(A')$ since $\frac{1}{2}(w_1 - w_0) < 0$ and $\frac{1}{2}(-w_2 + w_2) = 0$!)*
2. **Exact Minimal $n = 4$ Breakdown of ALL THREE Polytope Invariants:**
   - **$\mathcal{P}_{\mathrm{univ}}^{\mathrm{asym}}(A, w) \not\subseteq \mathcal{P}_{\mathrm{univ}}^{\mathrm{asym}}(A', w)$:** On $C_4$ ($0 \to 1 \to 2 \to 3 \to 0$), $w = [1, 1, 1, 1]$, edge $(0, 1)$: $p = e_1 \in \mathcal{P}(C_4, w)$ (via $f((1, 0), (1, 3)) = 1$), yet on $A' = C_4 \cup \{(1, 0)\}$, $(1, 0)$ leaves $U_{\mathrm{asym}}(1)$ and $z(1, 3) = 1$ gives $\operatorname{row}_{A'}(1) = +1 > 0$.
   - **$\mathcal{P}_{\mathrm{univ}}^{\mathrm{asym}}(A', w) \not\subseteq \mathcal{P}_{\mathrm{univ}}^{\mathrm{asym}}(A, w)$:** On $C_4$, $w = [1, 2, 3, 4]$, edge $(0, 1)$: $p = [3/7, 4/7, 0, 0] \in \mathcal{P}(A', w)$ (exact balance `0` via $f((0,3),(0,2)) = 9/7$, Type-2 $f((0,3),(1,3)) = 3/7$, $u(1,3) = 13/7$), yet on $C_4$ at $z(0,2) = z(1,3) = 1$, $p \cdot \operatorname{row}_{C_4} = \frac{3}{7}(-2) + \frac{4}{7}(+2) = +\frac{2}{7} > 0$.
   - **$\mathcal{P}_{\mathrm{univ}}^{\mathrm{asym}}(A, w) \cap \mathcal{P}_{\mathrm{univ}}^{\mathrm{asym}}(A', w) = \emptyset$:** On $A = C_4 + (2 \to 3)$ (`0->3, 1->2, 2->0, 2->3, 3->1`), $w = [2, 4, 7, 6]$ (total weight 19), edge $(2, 3)$:
     - $e_3 \in \mathcal{P}(A, w)$ (balance `-3`) and $e_2 \in \mathcal{P}(A', w)$ (balance `-2`),
     - Yet evaluating $z_A := \mathbf{1}_{E_{\mathrm{asym}}(A)}$ on $A$ gives $\operatorname{row}_A(z_A) = [+2, -1, +4, -3]$ and $z_{A'} := \mathbf{1}_{E_{\mathrm{compat}}(A')}$ on $A'$ gives $\operatorname{row}_{A'}(z_{A'}) = [-1, +1, -2, +2]$, satisfying
       $$4 \cdot \operatorname{row}_A(z_A) + 7 \cdot \operatorname{row}_{A'}(z_{A'}) = [+1,\ +3,\ +2,\ +2] \;>\; 0 \quad \text{at EVERY vertex!}$$
     Hence NO $p \in \Delta(V)$ can simultaneously certify $(A, w)$ and $(A', w)$! Consequently, any general $|D_1|$-induction via digon-symmetrization **MUST actively transport $p$ across $(u, v)$** (as seen here where support jumps from $u = 2$ in $A'$ to $v = 3$ in $A$). $\square$

### Theorem 6C (Unconditional All-Reflexive Residual Endomorphism on $\mathrm{Ext}(A, B_0)$)
For **every** finite reflexive relation $A$ (arbitrary digons & arbitrary non-edges!), let $B_0 := \Delta \cup E_{\mathrm{asym}}(A)$ and $D_2(A) := \{(u, v) : u \neq v \land A(u, v) \land A(v, u)\}$. For **every** compatible extension pair $(H_1, H_2) \in \mathrm{Ext}(A, B_0)$ (i.e. $A \subseteq H_1$, $B_0 \subseteq H_2$, $H_1 \cap H_2^T = \Delta$), let $R_1 := A \setminus H_1$ and $R_2 := B_0 \setminus H_2$ be the Left-Galois residuals. Then
$$\bigl(H_1',\ H_2'\bigr) \;:=\; \bigl(A \cup (R_1 \cdot B_0),\ (R_2 \cdot A) \setminus D_2(A)\bigr) \;\in\; \mathrm{Ext}(A, B_0).$$

**Proof (9 Lines):** Clearly $A \subseteq H_1'$ and $B_0 \subseteq (R_2 \cdot A) \setminus D_2(A) = H_2'$ (since $R_2$ is reflexive, $B_0 \subseteq A$, and $B_0 \cap D_2(A) = \emptyset$). For compatibility, suppose $u \neq v$, $H_1'(u, v)$, and $H_2'(v, u)$ (so $(v, u) \in R_2 \cdot A$ and $(v, u) \notin D_2(A)$).
- Notice $(u, v) \in A \implies \neg A(v, u)$ (since $(v, u) \notin D_2(A)$) $\implies (u, v) \in B_0 \subseteq R_1 \cdot B_0$. Hence in BOTH cases $(u, v) \in R_1 \cdot B_0$!
- Pick $x, y$ with $R_1(u, x) \land B_0(x, v)$ and $R_2(v, y) \land A(y, u)$.
- Since $A \cdot R_1 \subseteq H_1$ and $B_0 \cdot R_2 \subseteq H_2$, we obtain $H_1(y, x)$ and $H_2(x, y)$; compatibility of $(H_1, H_2)$ forces $x = y$.
- Now $B_0(x, v) \implies A(x, v) \implies H_1(x, v)$ and $R_2(v, x) \implies H_2(v, x)$; compatibility of $(H_1, H_2)$ forces $x = v$.
- Thus $R_1(u, v) \implies H_1(u, v)$ and $A(v, u)$. If $(v, u) \in B_0$ then $H_2(v, u)$, contradicting `Compatible H_1 H_2` with $u \neq v$; hence $A(v, u) \land \neg B_0(v, u)$, forcing $(v, u) \in D_2(A)$, contradicting $H_2'(v, u)$! $\blacksquare$

---

## 7. Lean 4.35 Formalization Blueprint for `OrientedAndAsymUnivCFZ.lean`

Every theorem above is **100% self-contained and pure-Mathlib** (reusing core defs from `UniversalCoupledCFZ.lean` or mirrored cleanly in namespace `AsymDomUnivCFZ`, zero external LP/topology/compactness axioms; `#print axioms` strictly in `[propext, Classical.choice, Quot.sound]`):

```lean
-- Module: cloud_ch_closure/lean/OrientedAndAsymUnivCFZ.lean
-- Imports:
--   import Mathlib.Data.Fin.VecNotation
--   import Mathlib.Data.Fintype.BigOperators
--   import Mathlib.Data.Fintype.Card
--   import Mathlib.Tactic
```

1. **Section 1 — Core Definitions, Simplified Payoff, `AsymDomHallFlowCert`, Transpose Duality, & All-$q$ Bridge (`~220 LoC`):**
   - `AsymDomUnivCFZ`, `asymArcs`, `symNonEdges`, `asymCoveredNonArcs`, `asymUncoveredNonArcs`, `symGamma`, `AsymDomHallFlowCert`.
   - `univCFZRow_asymDom_eq` (Lemma 1.1), `asymDomUnivCFZ_iff_homogCone` (Lemma 1.2).
   - `asymDomHallFlowCert_implies_weighted_sum_le_zero` & `asymDomHallFlowCert_implies_asymDomUnivCFZ` (Theorem 1.3 sufficiency).
   - `asymDomHallFlowCert_transpose_duality` (Theorem 1.4: exact `Nonempty (AsymDomHallFlowCert A w p) ↔ Nonempty (AsymDomHallFlowCert A.transpose p w)`).
   - `asymDomUnivCFZ_implies_weighted_SNCq_and_CHq` (Theorem 1.5: $z^{(\alpha)}|_{E_{\mathrm{asym}}} \equiv 1$ plugs directly into `univCFZRow_nested_chain_eq`).
2. **Section 2 — Semicomplete Weighted Median-Order Closure & One-Sided Sharpness (`~220 LoC`):**
   - `medianOrder_interval_asymmetry` (general $(\star)$ via swap permutation on `Fin n ≃ V` maximizing `Finset.univ.exists_max_image`).
   - `semicomplete_exists_asymCovered_ge_pos` (Step 3–4 `Nat.strong_induction_on` prefix proof for $w > 0$).
   - `semicomplete_exists_asymCovered_ge_nonneg` (5-line explicit $\varepsilon = \delta / (2(|V|+1))$ reduction).
   - `semicomplete_asymDomHallFlowCert_singleVertex` & `semicomplete_asymDomUnivCFZ` (Theorem 2A).
   - `reflN5_refutes_C1`, `semiN6_refutes_C1`, `semiN6_refutes_C2` (`fin_cases` + `norm_num`, Theorem 2B).
3. **Section 3 — Structural Reductions & Universal Independent-Set Blowup (`~260 LoC`):**
   - `asymDomUnivCFZ_of_asymOutClosed` & `asymDomHallFlowCert_lift_of_asymOutClosed` (Theorem 3A).
   - `asymDomHallFlowCert_lexProduct` & `asymDomUnivCFZ_of_lexProduct` (Theorem 3B).
   - `indepBlowupRel`, `indepBlowup_univCFZRow_eq`, `unweighted_asymDomUnivCFZ_iff_realWeighted`, `unweighted_oriented_univCFZ_iff_realWeighted`, `indepBlowup_preserves_girth` (Theorem 3C).
4. **Section 4 — Bang-Jensen–Huang Decomposition & All-Order Quasi-Transitive Closure (`~260 LoC`):**
   - `IsQuasiTransitive`, `esymRel`, `esymComp_isModule` & `esymQuotient_isSemicomplete` (Lemma QT.1).
   - `connected_exists_nonCutVertex` (5-line max-BFS-distance leaf lemma).
   - `scc_allOrNothing_of_quasiTransitive` (Lemma QT.2a) & `stronglyConnected_quasiTransitive_esym_disconnected` (Lemma QT.2).
   - `quasiTransitive_asymDomUnivCFZ_singleVertex` & `quasiTransitive_asymDomHallFlowCert` (Theorem 4).
5. **Section 5 — All-Order $\Delta^+(A_{\mathrm{asym}}) \le 1$ & $\Delta^-(A_{\mathrm{asym}}) \le 1$ Closure (`~180 LoC`):**
   - `cycle_plus_chordalDigons_singleVertex_le_zero` (6-line telescoping sum at predecessor $r$ of $w_{\min}$).
   - `maxAsymOutDegLeOne_asymDomUnivCFZ` & `maxAsymInDegLeOne_asymDomUnivCFZ` (Theorem 5).
6. **Section 6 — Atomic Separations, Sharp $n = 4$ Digon-Symmetrization No-Go, & All-Reflexive Endomorphism (`~160 LoC`):**
   - `ce5_asymDomHallFlowCert_v3` (explicit single-vertex cert on `CE5` separating `AsymDomUnivCFZ` from `ce5_refutes_arbitrary_reflexive_universalCoupledCFZ`).
   - `n3_digonSym_polytope_intersects` vs. `n4_digonSym_polytope_disjoint` (`4 * rA + 7 * rA' = ![1, 3, 2, 2] > 0` via `fin_cases` + `norm_num`, Theorem 6B).
   - `allReflexive_residual_endomorphism_isExtPair` (9-line proof of Theorem 6C).
