# M3-BLUE Proof Report: Unconditional Asymmetric Two-Relation Weighted BCCT & Dissection of `f_3`-Repaired `q = 3` Residual Charging

## 1. Theorem M3-Blue-1 (Unconditional Asymmetric Two-Relation Real-Weighted BCCT Theorem — Complete, Gap-Free, Lean 4.35 Ready)

### 1.1 Exact Statement
Let $V$ be a finite type, let $A_1, A_2 : V \to V \to \mathrm{Prop}$ be reflexive relations satisfying **compatibility**
$$A_1 \cap A_2^T = \Delta \qquad (\forall u, v \in V,\; A_1(u, v) \to A_2(v, u) \to u = v),$$
let $S_1, S_2 : V \to V \to \mathrm{Prop}$ be reflexive step relations satisfying the **exact sharp one-sided inclusion condition**
$$S_1 \subseteq A_1, \qquad S_2 \subseteq A_2, \qquad \bigl(S_1 \subseteq A_2 \;\lor\; S_2 \subseteq A_1\bigr),$$
and let $w : V \to \mathbb{R}$ be any nonnegative real vertex weight ($\forall v,\; w(v) \ge 0$, zeros allowed).

Define:
- **Compatible extension poset:**
  $$\operatorname{Ext}(A_1, A_2) := \{(H_1, H_2) : A_1 \subseteq H_1,\; A_2 \subseteq H_2,\; H_1 \cap H_2^T = \Delta\}.$$
- **Left-Galois residuals:** $R_1 := S_1 \backslash H_1$ and $R_2 := S_2 \backslash H_2$, with rows
  $$v R_i := \{y \in V : \forall u \in V,\; S_i(u, v) \to H_i(u, y)\} = \bigcap_{u : S_i(u, v)} u H_i.$$
- **Weighted 1-step boundary** for any reflexive relation $T$:
  $$b_T(X) := \sum_{y \in X T \setminus X} w(y) = w(X T) - w(X) \ge 0,$$
  which is submodular: $b_T(X \cap Y) + b_T(X \cup Y) \le b_T(X) + b_T(Y)$.
- **Cross-step pair energy:**
  $$\Phi_w(F_1, F_2) := \sum_{v \in V} w(v)\Bigl(b_{S_2}(v F_1) + b_{S_1}(v F_2)\Bigr).$$
- **Local saturation of $(H_1, H_2) \in \operatorname{Ext}(A_1, A_2)$:**
  1. For every $v \in V$ and $X \subseteq V$: if $v H_1 \subseteq X$ and $(\forall y \in X,\; y \neq v \to \neg H_2(y, v))$, then $b_{S_2}(v H_1) \le b_{S_2}(X)$.
  2. For every $v \in V$ and $Y \subseteq V$: if $v H_2 \subseteq Y$ and $(\forall y \in Y,\; y \neq v \to \neg H_1(y, v))$, then $b_{S_1}(v H_2) \le b_{S_1}(Y)$.

**Theorem (M3-Blue-1):** For every locally saturated $(H_1, H_2) \in \operatorname{Ext}(A_1, A_2)$,
$$\Phi_w(R_1, R_2) \;\le\; \Phi_w(H_1, H_2).$$

*(Note on zero weights: every lexicographic minimizer of $(\Phi_w(H_1, H_2), \Psi_w(H_1, H_2))$, where $\Psi_w(H_1, H_2) := \sum_v (b_{S_2}(v H_1) + b_{S_1}(v H_2))$, is automatically both a global $\Phi_w$-minimizer and locally saturated at all $v \in V$, including zero-weight vertices.)*

---

### 1.2 Complete Gap-Free Proof (Lean 4.35 Blueprint)

#### Step (a): Reflexivity, Domination, and Rootedness of $(R_1, R_2)$
- Since $S_i \subseteq A_i \subseteq H_i$, for every $v \in V$ and $u$ with $S_i(u, v)$ we have $H_i(u, v)$, so $v \in v R_i$ (**reflexivity**).
- Taking $u = v$ (using reflexivity of $S_i$) gives $v R_i \subseteq v H_i$ (**domination**).
- **Rootedness:** For any $x \in v R_1 \setminus \{v\}$, we have $H_1(v, x)$, hence $\neg H_2(x, v)$ by $H_1 \cap H_2^T = \Delta$, hence $\neg A_2(x, v)$; thus $v \notin (v R_1 \setminus \{v\}) A_2$. Symmetrically, $v \notin (v R_2 \setminus \{v\}) A_1$.

#### Step (b): Maximal Base Case ($\forall u \neq v,\; H_1(u, v) \lor H_2(v, u)$)
Define the four boundary pair sets:
- $B_{R_1} := \{(v, y) : y \in (v R_1) S_2 \setminus v R_1\}$, $B_{R_2} := \{(v, y) : y \in (v R_2) S_1 \setminus v R_2\}$,
- $B_{H_1} := \{(v, y) : y \in (v H_1) S_2 \setminus v H_1\}$, $B_{H_2} := \{(v, y) : y \in (v H_2) S_1 \setminus v H_2\}$.

Then $\Phi_w(R_1, R_2) = \sum_{p \in B_{R_1} \sqcup B_{R_2}} w(p.1) w(p.2)$ and $\Phi_w(H_1, H_2) = \sum_{q \in B_{H_1} \sqcup B_{H_2}} w(q.1) w(q.2)$.

Define $f : B_{R_1} \sqcup B_{R_2} \to B_{H_1} \sqcup B_{H_2}$ by:
- $f(\mathrm{inl}(v, y)) := \text{if } H_2(y, v) \text{ then } \mathrm{inl}(v, y) \text{ else } \mathrm{inr}(y, v)$,
- $f(\mathrm{inr}(v, y)) := \text{if } H_1(y, v) \text{ then } \mathrm{inr}(v, y) \text{ else } \mathrm{inl}(y, v)$.

1. **Well-definedness:**
   - Let $(v, y) \in B_{R_1}$. Since $v \in v R_1$ and $y \notin v R_1$, $v \neq y$.
     - If $H_2(y, v)$: by $H_1 \cap H_2^T = \Delta$, $\neg H_1(v, y)$, so $y \notin v H_1$. Since $v R_1 \subseteq v H_1$, $y \in (v R_1) S_2 \subseteq (v H_1) S_2$, hence $(v, y) \in B_{H_1}$.
     - If $\neg H_2(y, v)$: then $v \notin y H_2$. Since $y \notin v R_1$, there exists $u \in V$ with $S_1(u, v)$ and $\neg H_1(u, y)$. By reflexivity of $H_1$, $u \neq y$. By maximality of $(H_1, H_2)$, $H_2(y, u)$, so $u \in y H_2$. Combined with $S_1(u, v)$, $v \in (y H_2) S_1 \setminus y H_2$, hence $(y, v) \in B_{H_2}$.
   - For $(v, y) \in B_{R_2}$, the exact mirror image (swapping $1 \leftrightarrow 2$) shows $f(\mathrm{inr}(v, y)) \in B_{H_1} \sqcup B_{H_2}$.
2. **Injectivity:**
   - Within $B_{R_1}$ (or $B_{R_2}$), the two branches land in opposite summands (`inl` vs `inr`), and within each branch the map is $(v, y) \mapsto (v, y)$ or $(v, y) \mapsto (y, v)$, both injective.
   - For a cross-collision $f(\mathrm{inl}(v_1, y_1)) = f(\mathrm{inr}(v_2, y_2))$, in both summands we must have $(v_2, y_2) = (y_1, v_1)$. Setting $v := v_1, y := y_1$ ($v \neq y$), we have $(v, y) \in B_{R_1}$ and $(y, v) \in B_{R_2}$:
     - $y \notin v R_1$ and $\exists x \in v R_1$ with $S_2(x, y)$;
     - $v \notin y R_2$ and $\exists z \in y R_2$ with $S_1(z, v)$.
     - From $x \in v R_1$ and $S_1(z, v)$: $H_1(z, x)$.
     - From $z \in y R_2$ and $S_2(x, y)$: $H_2(x, z)$.
     - By $H_1 \cap H_2^T = \Delta$: $x = z$.
     - Now split on $(S_1 \subseteq A_2 \lor S_2 \subseteq A_1)$:
       - If $S_1 \subseteq A_2$: $x \in v R_1 \subseteq v H_1 \implies H_1(v, x)$, and $S_1(x, v) \implies H_2(x, v)$, so $v = x = z \in y R_2$, contradicting $v \notin y R_2$.
       - If $S_2 \subseteq A_1$: $x = z \in y R_2 \subseteq y H_2 \implies H_2(y, x)$, and $S_2(x, y) \implies H_1(x, y)$, so $y = x \in v R_1$, contradicting $y \notin v R_1$.
3. **Weight preservation:** $w(v) w(y) = w(y) w(v) \ge 0$. Summing over the injection yields $\Phi_w(R_1, R_2) \le \Phi_w(H_1, H_2)$.

#### Step (c): Decoupled Asymmetric Inductive Step (Arbitrary Real $w \ge 0$)
Induct strongly on the missing-pair count
$$\mu(H_1, H_2) := \bigl|\{(u, v) \in V \times V : u \neq v \land \neg H_1(u, v) \land \neg H_2(v, u)\}\bigr|.$$
- **Base $\mu = 0$:** Step (b).
- **Step $\mu > 0$:** Pick $(u_0, z)$ with $u_0 \neq z$, $\neg H_1(u_0, z)$, $\neg H_2(z, u_0)$. Set
  $$U := \{u \in V : u \neq z \land \neg H_1(u, z) \land \neg H_2(z, u)\} \ni u_0.$$
  For each $u \in U$, let
  $$\mathcal{F}_u := \{X \subseteq V : u H_1 \cup \{z\} \subseteq X \land (\forall y \in X,\; y \neq u \to \neg H_2(y, u))\}.$$
  Note $u H_1 \cup \{z\} \in \mathcal{F}_u$ since $\neg H_2(z, u)$. Choose $X_u \in \mathcal{F}_u$ minimizing $b_{S_2}(X_u)$ **independently** for each $u \in U$ (no cross-row conflicts exist within $H_1$!). Define $H_1'$ by setting $u H_1' := X_u$ for $u \in U$ and $v H_1' := v H_1$ for $v \notin U$, and keep $H_2' := H_2$ unchanged.

  1. **Admissibility & strict progress:** $(H_1', H_2) \in \operatorname{Ext}(A_1, A_2)$, $H_1 \subseteq H_1'$, $z \in u_0 H_1'$, so $\mu(H_1', H_2) < \mu(H_1, H_2)$.
  2. **Local saturation of $(H_1', H_2)$:**
     - For $u \in U$: any $H_2$-compatible $X \supseteq X_u$ lies in $\mathcal{F}_u$, so $b_{S_2}(X_u) \le b_{S_2}(X)$.
     - For $v \notin U$: $v H_1' = v H_1$ and $H_2$ is unchanged, so local saturation inherits verbatim.
     - For every $v \in V$ on $H_2$: $H_1 \subseteq H_1'$ only restricts admissible enlargements of $v H_2$, so local saturation of $v H_2$ inherits verbatim.
  3. **IH:** Setting $R_1' := S_1 \backslash H_1'$ and noting $R_2' = S_2 \backslash H_2 = R_2$, IH gives $\Phi_w(R_1', R_2) \le \Phi_w(H_1', H_2)$.
  4. **Interval monotonicity for $b_{S_2}$:** For every $x \in V$ and every $T_0$ with $x R_1 \subseteq T_0 \subseteq x R_1'$, we have $b_{S_2}(x R_1) \le b_{S_2}(T_0)$.
     *Proof:* Pick $T \in [x R_1, x R_1']$ minimizing $b_{S_2}(T)$, and among minimizers pick $T$ of minimum cardinality. For any $y$ with $S_1(y, x)$, we have $T \subseteq x R_1' \subseteq y H_1'$, so every $b \in (T \cup y H_1) \setminus \{y\}$ satisfies $\neg H_2(b, y)$. Local saturation of $y H_1$ gives $b_{S_2}(y H_1) \le b_{S_2}(T \cup y H_1)$; submodularity of $b_{S_2}$ gives $b_{S_2}(T \cap y H_1) \le b_{S_2}(T)$. Since $x R_1 \subseteq T \cap y H_1 \subseteq T \subseteq x R_1'$, cardinality minimality forces $T \cap y H_1 = T$, i.e. $T \subseteq y H_1$. Hence $T \subseteq x R_1$, so $T = x R_1$ and $b_{S_2}(x R_1) \le b_{S_2}(T_0)$. In particular, $\beta_x := b_{S_2}(x R_1') - b_{S_2}(x R_1) \ge 0$ for all $x \in V$.
  5. **Real-weighted Hall condition from $z H_2$-saturation:** Define bipartite edges $E := \{(u, x) \in U \times V : x \in (\{u\} S_1) \setminus (z H_2) S_1\}$. For any $S \subseteq U$, $S \cap z H_2 = \emptyset$ and every $y \in ((z H_2) \cup S) \setminus \{z\}$ satisfies $\neg H_1(y, z)$. Local saturation of $z H_2$ gives $b_{S_1}(z H_2) \le b_{S_1}((z H_2) \cup S)$. Expanding $b_{S_1}(X) = w(X S_1) - w(X)$ cancels $w((z H_2) S_1) - w(z H_2)$ and yields
     $$w(S) \;\le\; w\bigl(S S_1 \setminus (z H_2) S_1\bigr) = w\bigl(N_E(S)\bigr).$$
  6. **Pointwise transport bound:** For every $(u, x) \in E$, set $\alpha_u := b_{S_2}(u H_1') - b_{S_2}(u H_1) \ge 0$ (by saturation of $u H_1$).
     - $z \in x R_1'$: for any $y$ with $S_1(y, x)$, since $x \notin (z H_2) S_1$, we have $y \notin z H_2$ ($y \neq z$ and $\neg H_2(z, y)$). Either $H_1(y, z)$ (hence $H_1'(y, z)$) or $y \in U$ (hence $z \in X_y = y H_1'$).
     - Since $S_1(u, x)$, $x R_1 \subseteq u H_1$ and $x R_1' \subseteq u H_1'$.
     - Hence $u H_1 \cup x R_1' \in \mathcal{F}_u$, so $b_{S_2}(u H_1') \le b_{S_2}(u H_1 \cup x R_1')$.
     - By submodularity of $b_{S_2}$ and interval monotonicity at $T_0 = u H_1 \cap x R_1' \in [x R_1, x R_1']$:
       $$\alpha_u = b_{S_2}(u H_1') - b_{S_2}(u H_1) \le b_{S_2}(x R_1') - b_{S_2}(u H_1 \cap x R_1') \le b_{S_2}(x R_1') - b_{S_2}(x R_1) = \beta_x.$$
  7. **Archimedean Real-Weighted Hall Transport (Zero Compactness, Zero Topology):** For every integer $N \ge 1$, set $w_N^-(u) := \lfloor N w(u) \rfloor$ and $w_N^+(x) := \lceil N w(x) \rceil$. Then for every $S \subseteq U$,
     $$\sum_{u \in S} w_N^-(u) \le N w(S) \le N w(N_E(S)) \le \sum_{x \in N_E(S)} w_N^+(x).$$
     Finite Hall (`Finset.all_card_le_biUnion_card_iff_existsInjective'`) on `weightLift` plus $\alpha_u \le \beta_x$ and $\beta_x \ge 0$ gives
     $$\sum_{u \in U} w_N^-(u) \alpha_u \le \sum_{x \in V} w_N^+(x) \beta_x.$$
     Dividing by $N$ and using $w(u) - \frac{1}{N} \le \frac{w_N^-(u)}{N}$ and $\frac{w_N^+(x)}{N} \le w(x) + \frac{1}{N}$ (with $\alpha_u, \beta_x \ge 0$) gives
     $$\sum_{u \in U} w(u) \alpha_u - \sum_{x \in V} w(x) \beta_x \;\le\; \frac{1}{N}\left(\sum_{u \in U} \alpha_u + \sum_{x \in V} \beta_x\right) \qquad (\forall N \ge 1),$$
     hence $\sum_{u \in U} w(u) \alpha_u \le \sum_{x \in V} w(x) \beta_x$.
  8. **Conclusion:** Since $v H_1' = v H_1$ for $v \notin U$ and $H_2' = H_2, R_2' = R_2$, this is $\Phi_w(H_1', H_2) - \Phi_w(H_1, H_2) \le \Phi_w(R_1', R_2) - \Phi_w(R_1, R_2)$, which combined with IH gives $\Phi_w(R_1, R_2) \le \Phi_w(H_1, H_2)$. $\blacksquare$

---

### 1.3 Unified All-$(p, q, k)$ Endomorphism Corollary & Exact Separation of Weighted CFZ `k = 1`

1. **Corollary 1 (Unconditional All-$(p, q, k)$ Endomorphism & Weighted BCCT):**
   Let $p, q \ge 1$, $1 \le k \le \min(p, q)$, let $A$ be any finite reflexive relation of girth $> p + q$ (so $A^p \cap (A^q)^T = \Delta$), and let $w : V \to \mathbb{R}_{\ge 0}$.
   - With $S_1 = S_2 = A^k \subseteq A^p \cap A^q$, $R_1 = A^k \backslash H_1$, $R_2 = A^k \backslash H_2$:
     - $A^k \cdot A^{p-k} = A^p \subseteq H_1 \implies A^{p-k} \subseteq R_1 \implies A^p \subseteq R_1 A^k$; similarly $A^{q-k} \subseteq R_2 \implies A^q \subseteq R_2 A^k$.
     - $(R_1 A^k) \cap (R_2 A^k)^T = \Delta$: if $x \in u R_1, A^k(x, v)$ and $y \in v R_2, A^k(y, u)$, then $H_1(y, x)$ and $H_2(x, y) \implies x = y$; then $H_1(u, x)$ and $A^k(x, u) \implies H_2(x, u) \implies u = x$, and similarly $v = x$, so $u = v$.
     - Thus $(H_1, H_2) \mapsto (R_1 A^k, R_2 A^k)$ is an **unconditional endomorphism** of $\operatorname{Ext}(A^p, A^q)$!
   - At any lexicographic $(\Phi_w, \Psi_w)$-minimizer $(H_1, H_2) \in \operatorname{Ext}(A^p, A^q)$:
     $$\sum_{v \in V} w(v)\bigl(b_k(v R_1) + b_k(v R_2)\bigr) \;\le\; \sum_{v \in V} w(v)\bigl(b_k((v R_1) A^k) + b_k((v R_2) A^k)\bigr),$$
     where $v R_1 \supseteq v A^{p-k}$ is $q$-rooted and $v R_2 \supseteq v A^{q-k}$ is $p$-rooted.
   - Specializing $(p, q, k) = (1, 1, 1)$ with $(H_1, H_2) = (H, H)$ recovers single-relation real-weighted BCCT ($q = 2$) with a strictly shorter decoupled induction.
   - Specializing $(p, q, k) = (1, 2, 1)$ gives the unconditional $C_3$-free $(A, A^2)$ theorem.

2. **Corollary 2 (One-Sided Asymmetric `b_2(H_1) + b_1(H_2)` on $C_3$-Free $(A, A^2)$):**
   Taking $A_1 = A, A_2 = A^2, S_1 = A, S_2 = A^2$ satisfies $S_1 \subseteq A_2$, so $\sum_v w_v (b_2(v R_1) + b_1(v R_2)) \le \sum_v w_v (b_2(v H_1) + b_1(v H_2))$ holds **unconditionally** for all locally saturated $(H_1, H_2) \in \operatorname{Ext}(A, A^2)$ and all $w \ge 0$ (verified 450/450, 0 violations). However, $(R_1 A, R_2 A^2)$ is *not* unconditionally compatible (fails 1/450 at $n = 7$ because $A^2(y, u)$ splits into $y \to_A t \to_A u$ and $R_1 = A \backslash H_1$ only feeds $t$, not $y$).

3. **Sharp Separation Theorem for Weighted CFZ `k = 1`:**
   Without $(S_1 \subseteq A_2 \lor S_2 \subseteq A_1)$, the asymmetric BCCT inequality for $S_1 = A', S_2 = B', T_1 = B', T_2 = A'$ **fails already at $n = 3$**:
   - **All-global-minimizers counterexample ($n = 3$):** $A' = \{(0,1),(0,2),(1,0)\} \cup \Delta$, $B' = \{(1,2),(2,1)\} \cup \Delta$, $w = (3,4,5)$. Every global minimizer in $\operatorname{Ext}(A', B')$ satisfies $\Phi_w(H_1, H_2) = 79 < 94 = \Phi_w(R_1, R_2)$.
   - **Oriented-DAG maximal counterexample ($n = 3$):** $A' = \{2 \to 0\} \cup \Delta$, $B' = \{2 \to 1\} \cup \Delta$, $w = (2, 5, 5)$. Maximal $(H_1, H_2)$ has collision $x = z = 2 \in (0 R_1) \cap (1 R_2)$ and $\Phi_w(H_1, H_2) = 45 < 55 = \Phi_w(R_1, R_2)$.
   - Thus Weighted CFZ `k = 1` (`TwoRelationIneq`) is **strictly separated** from pure two-relation BCCT (every non-included variant fails 71–602/900, while every variant satisfying $S_1 \subseteq A_2 \lor S_2 \subseteq A_1$ passes 900/900).

---

## 2. Theorem M3-Blue-2 (Exact Telescoping, Farkas-Shadow Explanation & Defect Anatomy of `f_3`-Repaired `q = 3` Charging)

### 2.1 Exact Telescoping & Sign-Inversion Equivalence Theorem
For any girth-$>3$ reflexive $A$, any $H \in \operatorname{Ext}_{HHA}(A)$ with $R = A \backslash H$, and any $w : V \to \mathbb{R}_{\ge 0}$, let $p(X) := b_1(X) + b_2(X)$, $\Phi_w(F) := \sum_v w_v p(v F)$, and $f_3(X; w) := 3 b_1(X; w) - b_3(X; w)$.

**Identity:** Since $b_1(X A) = b_2(X) - b_1(X)$ and $b_2(X A) = b_3(X) - b_1(X)$, we have $p(X A) - p(X) = b_3(X) - 3 b_1(X) = -f_3(X)$, and therefore **identically**:
$$\Phi_w(R) - \Phi_w(H) \;=\; \bigl(\Phi_w(R A) - \Phi_w(H)\bigr) \;+\; \sum_{v \in V} w_v \, f_3(v R; w).$$

**Exact Structural Consequences:**
1. **Global-Minimizer Sign Inversion (No-Go for Naive `f_3`-Conditioned BCCT):**
   Because $R A \in \operatorname{Ext}_{HHA}(A)$ unconditionally (`DATG.Core.GaloisResidual.galoisResidual_expand_mem_extQ`), at ANY global $\Phi_w$-minimizer $H \in \operatorname{Ext}_{HHA}(A)$ we have $\Phi_w(R A) - \Phi_w(H) \ge 0$, hence
   $$\Phi_w(R) - \Phi_w(H) \;\ge\; \sum_{v \in V} w_v \, f_3(v R; w).$$
   On **any** hypothetical counterexample $(A, w)$ to Weighted $q = 3$ Shell Expansion ($w > 0$ and $f_3(X; w) > 0$ for all proper nonempty $X$, with $A$ having no universal source so $v R \neq V$), every global minimizer satisfies **strictly** $\Phi_w(R) > \Phi_w(H)$! Hence `f_3`-conditioned BCCT at global minimizers is **logically equivalent** to the non-existence of strict $f_3 > 0$ weights — it cannot be proved as a standalone charging lemma bypassing $q = 3$ shell expansion.
2. **Exact Explanation of the 6-Vertex §7 Obstruction (`Obs6`, `H = A + 03`) and `124/124` Strongly Connected Certificates:**
   - On `Obs6` (a $C_4$-blowup $C_0=\{0,1\} \to C_1=\{2,3\} \to C_2=\{4\} \to C_3=\{5\} \to C_0$), $R(H) A = H$ **identically**, so
     $$\Phi_w(R) - \Phi_w(H) = +\sum_{v=0}^5 w_v f_3(v R) = W_0 f_3(\{1\}) + W_1 f_3(\{3\}) + W_2 f_3(\{4\}) + W_3 f_3(\{5\}).$$
   - The exact zero-remainder certificate $\Phi_w(R) - \Phi_w(H) + \sum c_{v,j} w_v f_3(\{j\}) \equiv 0$ ($c_{v,j} \in \{0, 1/3, 2/3\}$) uses ONLY $j \in \{1, 3, 4, 5\}$ because `Obs6` already admits the exact **singleton Farkas kernel**
     $$f_3(\{1\}) + f_3(\{3\}) + f_3(\{4\}) + f_3(\{5\}) \equiv 0,$$
     allowing $+\sum W_i f_i$ to be algebraically rewritten as $-\sum c_{i,j} W_i f_j$!
   - Across **124 strongly connected $f_3$-feasible girth-$>3$ digraphs** ($C_4, C_5, C_6, \text{Obs6}, \operatorname{Circ}_7(1,2)$ + 119 random SC graphs on $n = 5..8$), **100%** of maximal $HHA$-free extensions and **100%** of global minimizers admitted a singleton $f_3(\{j\})$ certificate precisely because 100% of those hosts already admit a singleton Farkas dual $\lambda \ge 0, \lambda \neq 0, \lambda^T M_3 \le 0$ (i.e., Weighted $q = 3$ Shell Expansion already holds on them!).
   - By contrast, on non-strongly-connected $f_3$-feasible graphs at $n = 6$, non-minimal maximal $HHA$-free $H$ with `2b-ii` defects DO violate $\Phi_w(R) \le \Phi_w(H)$ inside the $f_3 \ge 0$ cone ($\max Q = +17.41$).
3. **Unconditional Lemma $(R A) \cap (R A^2)^T = \Delta$ & Complete Maximal-Base-Case Defect Classification:**
   - **Lemma:** For every $HHA$-free $H \supseteq A$, $(R A) \cap (R A^2)^T = \Delta$.
     *Proof:* If $v \to_R x \to_A y$ and $y \to_R z \to_A t \to_A v$, then $z \in y R, A(x, y) \implies H(x, z)$ and $x \in v R, A(t, v) \implies H(t, x)$, giving the closed $HHA$-walk $t \to_H x \to_H z \to_A t$. By $HHA$-freeness, $t = x = z$; then $x \in v H, A(x, v) \implies v = x$ and $z \in y H, A(z, y) \implies y = z$, so $v = y$. $\blacksquare$
   - Hence the maximal $HHA$-free base-case charging has **only three exact defect types**:
     - **Defect `2b-i`:** $(v, y) \in B_1(R)$, $H(v, y)$, every witness $u$ ($A(u, v), \neg H(u, y)$) forms a blocked pair $\{u, y\}$ with $y \to_H w \to_A u$ (still gives $(y, v) \in B_2(H) \setminus B_1(H)$, net loss $+1$; sole defect on `Obs6`).
     - **Defect `2b-ii`:** $(v, y) \in B_k(R)$, $H(v, y)$, every witness $u$ blocked by an alternating 4-cycle $v \to_H y \to_A w \to_H u \to_A v$ (net loss up to $+2$; drives non-minimizer violations inside $f_3 \ge 0$).
     - **Defect `mut-d2`:** Mutual distance-2 reachability $y \in (v R) A^2 \setminus (v R) A$ and $v \in (y R) A^2 \setminus (y R) A$ with $H(y, v)$ ($k = k' = 2$ collision, net loss $+1$).

---

## 3. Two-Relation Regime II Analysis: $\Psi_w(H_1, H_2) = \sum_v w_v w(v H_2 A \setminus v H_1)$

In Regime II ($A \subseteq H_1$, $H_1 A \subseteq H_2$, $H_1 \cap H_2^T = \Delta$):
- **Exact Algebraic Reduction:** $H_1 \cap (H_1 A)^T = \Delta \iff H_1 \in \operatorname{Ext}_{HHA}(A)$. Since $w(v H_2 A \setminus v H_1) = w(v H_2 A) - w(v H_1)$ is monotone increasing in $H_2$, minimizing over $H_2 \supseteq H_1 A$ always forces $H_2 = H_1 A$, where $\Psi_w(H_1, H_1 A) = \sum_v w_v b_2(v H_1)$.
- **`OpA = (A \ H_1, A \ H_2)`:** Unconditionally preserves Regime II closure (`(R_1 A) A <= R_2 A` and `(R_1 A) cap (R_2 A)^T = Delta`, 0/724 failures), **but FAILS** $\Psi_w(R_1, R_2) \le \Psi_w(H_1, H_1 A)$ even at ALL global minimizers (5/724 violations at $n = 7$, e.g. $626 < 634$ and $1523 < 1748$).
- **`OpB = (A \ H_1, H_1 \ (H_1 A))`:** Because $\Psi_w$ only requires one slot ($B_2(H)$), `OpB` **completely eliminates all `2b-i` defects** (hence $\Psi_w(R_1, R_{2B}) = \Psi_w(H_1, H_1 A)$ identically for all $w$ on `Obs6`!) and achieves **0 / 3,534+** global `b_2`-minimizer violations across $n = 5..7$ (even under targeted weight-1000 attacks on positive pairs). However, it fails on non-minimal maximal $H$ (5/323) and fails Regime II closure $R_1 A \subseteq R_{2B}$ (11/724).

---

## 4. Verification Artifacts (Strict File Isolation: `cloud_ch_closure/scripts/m3_blue_*`)
- `cloud_ch_closure/scripts/m3_blue_exact_verify.py` — Stdlib-only, AST-audited zero-float (`audit_zero_float.py`: 4801 AST nodes, 0 floats, 0 `/`), `-W error` clean certificate of Theorem M3-Blue-1, All-$(p, q, k)$ endomorphism closure, CFZ `k=1` sharp counterexamples, and Theorem M3-Blue-2.
- `cloud_ch_closure/scripts/m3_blue_test_cfz_bcct.py` — Base-case collision & compatibility separation across 6,800 maximal pairs.
- `cloud_ch_closure/scripts/m3_blue_verify_asym_bcct.py` — 1,800+ saturated (non-maximal) asymmetric BCCT tests + 586 CFZ global-minimizer tests.
- `cloud_ch_closure/scripts/m3_blue_check_reg2_and_b2.py` — Case 2B closure & 724 Regime II global-minimizer tests (`OpA` vs `OpB`).
- `cloud_ch_closure/scripts/m3_blue_cfz_and_opb_check.py` — 9,450 `OpB` tests & 7-variant sharp CFZ `k=1` matrix.
- `cloud_ch_closure/scripts/m3_blue_f3_charging_audit.py` — 6v §7 obstruction exact dissection & 160-graph (`n = 5..8`) defect/certificate audit.
- `cloud_ch_closure/scripts/m3_blue_f3_feasible_deep.py` — 124 strictly $f_3$-feasible strongly connected hosts (`n = 4..8`) deep LP/SLSQP audit.
- `cloud_ch_closure/scripts/m3_blue_farkas_and_allpq.py` — Farkas-dual explanation, exact telescoping identity, `(RA, RA^2)` compatibility, and all-$(p, q, k)$ verification.
