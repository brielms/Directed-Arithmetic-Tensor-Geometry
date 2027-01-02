# DATG Core v7 — Pillar 2: Noncommutative Rank (`nc-rank`), Wong Sequences, Operator Scaling, & Quiver Semi-Invariants

**Role:** Core Architect `P2-NCRANK-QUIVER`  
**Target Lean Module (Blueprint):** `cloud_core_v7/lean/NoncommutativeRankAndQuivers.lean` (`DATG.Core.NoncommutativeRankAndQuivers`)  
**Exact Computational Verifier:** `cloud_core_v7/scripts/p2_verify_exact.py` (`AST PASS` & `RUN PASS` via `python3 -u -B -W error tools/audit_zero_float.py`)  
**Toolchain & Standards:** `leanprover/lean4:v4.35.0`, pure-Mathlib imports, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom axioms, all public declarations audited strictly within `{propext, Classical.choice, Quot.sound}`.

---

## Executive Architecture

`DATG/Core/` previously had bilinear traced symplectic forms (`DATG/Core/SymplecticChannels.lean`) and problem-specific `CH` pencils (`cloud_ch_closure/lean/NcRankPencil.lean`, `DMLatticeBridgeAndL4.lean`), but **no general target-agnostic Core engine** for noncommutative rank, Wong sequences, operator scaling, or quiver semi-invariants.

Pillar 2 closes that foundational gap with **four unified core layers** and **three exact cross-target bridges**:

1. **Section 1 — General Matrix-Space `ncRank`, Universal Blowup Bound, All-Odd Commutative/Noncommutative Separation, & Modular Shrunk-Subspace Lattice** (characteristic-free over every field $K$, including $\operatorname{char} K = 2$).
2. **Section 2 — Exact First & Second Wong Sequences, Orthogonal Duality, Canonical $V_{\min}/V_{\max}$ Extraction, & Unconditional Field-Free Constructive Blowup Augmentation** (Ivanyos–Qiao–Subrahmanyam Core Engine, working over every field $K$, including $\mathbb{F}_2$).
3. **Section 3 — Gurvits Operator Scaling, Exact Trace-SOS & Polystability Identity, $\varepsilon$-Stopping Criterion, Operator Capacity Master Bounds, & King / Schofield–Derksen–Weyman Quiver Semi-Invariants**.
4. **Section 4 — Exact Cross-Target Bridges:**
   - **`CH(q)`:** Exact embedding of `NcRankPencil.D_r`, a new **`L5 = L4` Collapse & Slot-Uniform Vertex-Decoupling Theorem**, automatic 2-step Wong extraction on `C_4` and the 7-vertex `L3 > L1` benchmark, and exact algebraic separation proving higher-degree quiver semi-invariants transcend static bilinear `Sp_{2d}` forms.
   - **`SNC` ($q = 2$, solved Sept 2026):** Weighted Hall transport as exact bipartite doubly-stochastic scaling, flow-cut identity, and zero `rk_1`/`ncRank` gap.
   - **`Tuza` / 3-Uniform Hypergraph Packing:** Exact `rk_1 < ncRank` gaps on both Lovász's LMP triangle-packing space $\mathcal{L}_{\mathrm{pack}}(G)$ (`K_4`: `4 < 5`, `K_5`: `8 < 9`) and the alternating 3-tensor contraction space $\mathcal{L}_\wedge(\mathcal{H})$ (`ν·K_3`: `2ν < 3ν`, `K_4`: `4 < 6` with unit determinant `+1`), plus the unconditional transversal shrunk-subspace bound $\operatorname{ncRank}(\mathcal{L}_\wedge(\mathcal{H}; U \setminus C)) \le 2\tau(\mathcal{H})$.

---

## Section 1: General Matrix-Space Noncommutative Rank & Shrunk-Subspace Duality

Let $K$ be an **arbitrary field** (finite or infinite, any characteristic including $\operatorname{char} K = 2$). Let $P, Q$ be finite index types with $p = |P|$, $q = |Q|$ (more generally finite-dimensional $K$-vector spaces $E, F$ with $\dim E = q$, $\dim F = p$).

### Definitions

Given a matrix space $\mathcal{L} \le M_{P \times Q}(K)$ (equivalently a submodule $\mathcal{L} \le \operatorname{Hom}_K(E, F)$, or spanned by a finite tuple $A : \iota \to M_{P \times Q}(K)$):

1. **Space Image:** For $V \le K^Q$,
   $$\mathcal{L} \cdot V := \bigsqcup_{M \in \mathcal{L}} M(V) = \operatorname{span}_K \{ M v \mid M \in \mathcal{L},\, v \in V \} \le K^P.$$
   If $\mathcal{L} = \operatorname{span}_K\{A_i : i \in \iota\}$, then $\mathcal{L} \cdot V = \bigsqcup_{i \in \iota} A_i(V)$ (independent of basis choice).
2. **Shrunk-Subspace Score & Noncommutative Rank (Fortin–Reutenauer / Cohn inner rank):**
   $$f_{\mathcal{L}}(V) := q - \dim_K V + \dim_K(\mathcal{L} \cdot V) \in \mathbb{N}, \qquad \operatorname{ncRank}(\mathcal{L}) := \min_{V \le K^Q} f_{\mathcal{L}}(V).$$
   (Well-defined since $0 \le \dim_K V \le q$ and $f_{\mathcal{L}}(V) \in \mathbb{N}$.)
3. **Zero-Block Score:** Using the standard nondegenerate dot product $\langle u, w \rangle = \sum_{a \in P} u_a w_a$ on $K^P$ (nondegenerate in every characteristic, including $\operatorname{char} K = 2$), for $U \le K^P$ and $V \le K^Q$ satisfying $U^\top \mathcal{L} V = 0$ (i.e., $\mathcal{L} \cdot V \le U^\perp$), set
   $$z(U, V) := p + q - \dim_K U - \dim_K V.$$
4. **$d$-Blowup Matrix & Blowup Rank:** For a finite index type $D$ with $d = |D| \ge 1$ and $X : \iota \to M_{D \times D}(K)$,
   $$B(A, X) := \sum_{i \in \iota} A_i \otimes X_i \in M_{(P \times D) \times (Q \times D)}(K),$$
   $$\operatorname{maxBlowupRank}_d(\mathcal{L}) := \max_{X : \iota \to M_d(K)} \operatorname{rank}(B(A, X)) \in \mathbb{N}, \qquad \operatorname{rk}_d(\mathcal{L}) := \frac{\operatorname{maxBlowupRank}_d(\mathcal{L})}{d} \in \mathbb{Q}.$$
   Note $\operatorname{rk}_1(\mathcal{L}) = \max_{M \in \mathcal{L}} \operatorname{rank}(M)$ is the classical commutative rank.

---

### Theorem 1.1 (Zero-Block Equivalence & Exact Transpose Invariance)

Over every field $K$:
1. $\operatorname{ncRank}(\mathcal{L}) = \min \{ p + q - \dim U - \dim V \mid U \le K^P,\, V \le K^Q,\, \mathcal{L} \cdot V \le U^\perp \}$.
2. $\operatorname{ncRank}(\mathcal{L}^\top) = \operatorname{ncRank}(\mathcal{L})$, where $\mathcal{L}^\top = \{ M^\top \mid M \in \mathcal{L} \} \le M_{Q \times P}(K)$.
3. $0 \le \operatorname{ncRank}(\mathcal{L}) \le \min(p, q)$.

**Proof.**
1. Fix $V \le K^Q$. Since $\langle \cdot, \cdot \rangle$ on $K^P$ is nondegenerate over every field $K$, we have $\mathcal{L} \cdot V \le U^\perp \iff U \le (\mathcal{L} \cdot V)^\perp$, and $\dim_K((\mathcal{L} \cdot V)^\perp) = p - \dim_K(\mathcal{L} \cdot V)$. Maximizing $\dim_K U$ over $U \le (\mathcal{L} \cdot V)^\perp$ attains $U = (\mathcal{L} \cdot V)^\perp$, giving
   $$\min_{\mathcal{L} \cdot V \le U^\perp} (p + q - \dim U - \dim V) = p + q - \big(p - \dim(\mathcal{L} \cdot V)\big) - \dim V = q - \dim V + \dim(\mathcal{L} \cdot V) = f_{\mathcal{L}}(V).$$
2. For any $U \le K^P$, $V \le K^Q$, and $M \in \mathcal{L}$, dot-product adjointness gives $\langle u, M v \rangle = \langle v, M^\top u \rangle$, so $U^\top \mathcal{L} V = 0 \iff V^\top \mathcal{L}^\top U = 0$. Taking the minimum of $p + q - \dim U - \dim V$ over identical feasible pairs yields $\operatorname{ncRank}(\mathcal{L}) = \operatorname{ncRank}(\mathcal{L}^\top)$.
3. Taking $V = \bot$ gives $\operatorname{ncRank}(\mathcal{L}) \le f_{\mathcal{L}}(\bot) = q$; taking $V = \top$ gives $\operatorname{ncRank}(\mathcal{L}) \le \dim(\mathcal{L} \cdot K^Q) \le p$. $\square$

---

### Theorem 1.2 (Universal Blowup Bound & Superadditive Chain)

Over every field $K$, for every spanning tuple $A : \iota \to M_{P \times Q}(K)$ of $\mathcal{L}$, every $d = |D| \ge 1$, and every $X : \iota \to M_{D \times D}(K)$:
1. $\operatorname{rank}\!\left(\sum_{i \in \iota} A_i \otimes X_i\right) \le d \cdot \operatorname{ncRank}(\mathcal{L})$.
2. **Block-diagonal superadditivity:** $\operatorname{maxBlowupRank}_{d_1 + d_2}(\mathcal{L}) \ge \operatorname{maxBlowupRank}_{d_1}(\mathcal{L}) + \operatorname{maxBlowupRank}_{d_2}(\mathcal{L})$.
3. **Cleared-denominator rank chain:** $d \cdot \operatorname{rk}_1(\mathcal{L}) \le \operatorname{maxBlowupRank}_d(\mathcal{L}) \le d \cdot \operatorname{ncRank}(\mathcal{L})$, hence in $\mathbb{Q}$:
   $$\operatorname{rk}_1(\mathcal{L}) \le \operatorname{rk}_d(\mathcal{L}) \le \operatorname{ncRank}(\mathcal{L}).$$

**Proof (6-line coordinate-free tensor lift).**
1. Let $B = \sum_i A_i \otimes X_i$ and let $T = \operatorname{mulVecLin} B : K^{Q \times D} \to K^{P \times D}$. Fix an arbitrary subspace $V \le K^Q$ and set $W := \mathcal{L} \cdot V \le K^P$. Define the tensor-lifted subspaces
   $$\widehat{V} := \{ f : Q \times D \to K \mid \forall j \in D,\, f(\cdot, j) \in V \} \simeq_K (D \to V),$$
   $$\widehat{W} := \{ g : P \times D \to K \mid \forall i \in D,\, g(\cdot, i) \in W \} \simeq_K (D \to W),$$
   so $\dim \widehat{V} = d \dim V$ and $\dim \widehat{W} = d \dim W$. For any $f \in \widehat{V}$ and $d_1 \in D$,
   $$(B f)(\cdot, d_1) = \sum_{i \in \iota} \sum_{d_2 \in D} (X_i)_{d_1, d_2} \cdot A_i\big(f(\cdot, d_2)\big) \in W,$$
   hence $T(\widehat{V}) \le \widehat{W}$. Let $\pi : K^{P \times D} \to K^{P \times D} / \widehat{W}$ be the canonical quotient map. Since $\widehat{V} \le \ker(\pi \circ T)$, rank-nullity on $\pi \circ T$ gives
   $$\dim \operatorname{im}(\pi \circ T) = d q - \dim \ker(\pi \circ T) \le d q - \dim \widehat{V} = d(q - \dim V).$$
   Meanwhile, restricting $\pi$ to $\operatorname{im}(T)$ has kernel $\operatorname{im}(T) \cap \widehat{W} \le \widehat{W}$ and image $\operatorname{im}(\pi \circ T)$, so
   $$\operatorname{rank}(B) = \dim \operatorname{im}(T) = \dim \operatorname{im}(\pi \circ T) + \dim(\operatorname{im}(T) \cap \widehat{W}) \le d(q - \dim V) + d \dim W = d \cdot f_{\mathcal{L}}(V).$$
   Taking the minimum over $V \le K^Q$ gives $\operatorname{rank}(B) \le d \cdot \operatorname{ncRank}(\mathcal{L})$.
2. Given $Y_i \in M_{d_1}(K)$ and $Z_i \in M_{d_2}(K)$, taking block-diagonal $X_i = \operatorname{diag}(Y_i, Z_i) \in M_{d_1 + d_2}(K)$ produces a block-diagonal sum $B(A, Y) \oplus B(A, Z)$, whose rank is $\operatorname{rank}(B(A, Y)) + \operatorname{rank}(B(A, Z))$.
3. Setting $X_i = c_i I_d$ for an optimal $d = 1$ combination $M = \sum c_i A_i$ yields $B = M \otimes I_d$ of rank $d \cdot \operatorname{rank}(M) = d \cdot \operatorname{rk}_1(\mathcal{L})$, establishing $d \cdot \operatorname{rk}_1(\mathcal{L}) \le \operatorname{maxBlowupRank}_d(\mathcal{L}) \le d \cdot \operatorname{ncRank}(\mathcal{L})$. $\square$

---

### Theorem 1.3 (Exact Blowup Multiplicativity of `ncRank`)

Over every field $K$ and every $d = |D| \ge 1$, let $\mathcal{L}^{(d)} := \mathcal{L} \otimes M_d(K) = \operatorname{span}_K \{ A \otimes E_{a,b} \mid A \in \mathcal{L},\, a, b \in D \} \le M_{(P \times D) \times (Q \times D)}(K)$. Then:
$$\operatorname{ncRank}\!\big(\mathcal{L} \otimes M_d(K)\big) = d \cdot \operatorname{ncRank}(\mathcal{L}).$$

**Proof.**
- ($\le$): For any $V \le K^Q$, the lifted subspace $\widehat{V} = V^D \le K^{Q \times D}$ satisfies $\mathcal{L}^{(d)} \cdot \widehat{V} \le (\mathcal{L} \cdot V)^D$, so $f_{\mathcal{L}^{(d)}}(\widehat{V}) \le d \cdot f_{\mathcal{L}}(V)$. Minimizing over $V$ gives $\operatorname{ncRank}(\mathcal{L}^{(d)}) \le d \cdot \operatorname{ncRank}(\mathcal{L})$.
- ($\ge$): Let $\widetilde{V} \le K^{Q \times D} \cong (D \to K^Q)$ be arbitrary. For each $b \in D$, let $V_b := \{ f(\cdot, b) \mid f \in \widetilde{V} \} \le K^Q$, and set $V_{\mathrm{sum}} := \bigsqcup_{b \in D} V_b \le K^Q$. Clearly $\widetilde{V} \le \prod_{b \in D} V_b \le (V_{\mathrm{sum}})^D$, so $\dim \widetilde{V} \le d \cdot \dim V_{\mathrm{sum}}$. On the other hand, for every $a, b \in D$ and every $A \in \mathcal{L}$, applying $A \otimes E_{a, b} \in \mathcal{L}^{(d)}$ to $\widetilde{V}$ produces $e_a \otimes A(V_b)$ supported on slice $a$. Taking the span over all $A \in \mathcal{L}$ and $a, b \in D$ yields the exact product
  $$\mathcal{L}^{(d)} \cdot \widetilde{V} = \prod_{a \in D} \left(\bigsqcup_{b \in D} \mathcal{L} \cdot V_b\right) = \big(\mathcal{L} \cdot V_{\mathrm{sum}}\big)^D,$$
  so $\dim(\mathcal{L}^{(d)} \cdot \widetilde{V}) = d \cdot \dim(\mathcal{L} \cdot V_{\mathrm{sum}})$. Therefore
  $$f_{\mathcal{L}^{(d)}}(\widetilde{V}) = d q - \dim \widetilde{V} + d \dim(\mathcal{L} \cdot V_{\mathrm{sum}}) \ge d \big(q - \dim V_{\mathrm{sum}} + \dim(\mathcal{L} \cdot V_{\mathrm{sum}})\big) = d \cdot f_{\mathcal{L}}(V_{\mathrm{sum}}) \ge d \cdot \operatorname{ncRank}(\mathcal{L}). \quad \square$$

---

### Theorem 1.4 (Characteristic-Free Commutative vs. Noncommutative Rank Separation: `L_skew3` & All-Odd `L_alt(2k+1)`)

Let $K$ be **any field** (including $\operatorname{char} K = 2$, e.g., $\mathbb{F}_2$).

1. **Canonical $3 \times 3$ Separation (`L_skew3`):** Let $A_1 = E_{12} - E_{21}$, $A_2 = E_{13} - E_{31}$, $A_3 = E_{23} - E_{32} \in M_3(K)$, and $L_{\mathrm{skew3}} := \operatorname{span}_K(A_1, A_2, A_3)$. Then:
   - $\operatorname{rk}_1(L_{\mathrm{skew3}}) = 2$;
   - For every commutative ring $R$, every $d \ge 1$, and all $X_2, X_3 \in M_d(R)$, the exact block-commutator identity holds:
     $$\det\!\big(A_1 \otimes I_d + A_2 \otimes X_2 + A_3 \otimes X_3\big) = \det\!\big([X_3, X_2]\big) = \det(X_3 X_2 - X_2 X_3);$$
   - At $d = 2$ with $X_1 = I_2$, $X_2 = E_{12}$, $X_3 = E_{21}$, $[X_3, X_2] = \operatorname{diag}(-1, 1)$ has $\det = -1 \neq 0$ over **every** field $K$ (including $\operatorname{char} K = 2$ where $-1 = 1 \neq 0$), certifying
     $$\operatorname{rk}_1(L_{\mathrm{skew3}}) = 2 < 3 = \operatorname{rk}_2(L_{\mathrm{skew3}}) = \operatorname{ncRank}(L_{\mathrm{skew3}})$$
     with exact blowup threshold $d = 2$.
2. **All-Odd Generalization (`L_alt(2k+1)`, zero anti-Zeno):** For **every** $k \ge 1$ ($n = 2k + 1$), let $L_{\mathrm{alt}(2k+1)} := \operatorname{span}_K\{ E_{ij} - E_{ji} \mid 1 \le i < j \le 2k + 1 \} \le M_{2k+1}(K)$ (the alternating matrices with zero diagonal). Over **every** field $K$ (including $\operatorname{char} K = 2$):
   $$\operatorname{rk}_1(L_{\mathrm{alt}(2k+1)}) = 2k < 2k + 1 = \operatorname{rk}_2(L_{\mathrm{alt}(2k+1)}) = \operatorname{ncRank}(L_{\mathrm{alt}(2k+1)}).$$

**Proof.**
1. Every $M = x A_1 + y A_2 + z A_3 \in L_{\mathrm{skew3}}$ annihilates $v = (z, -y, x)^\top$ identically in every characteristic ($0 \cdot z + x(-y) + y x = 0$, etc.). If $(x,y,z) \neq 0$, then $v \neq 0$, so $\dim \ker M \ge 1$ and $\operatorname{rank}(M) \le 2$; if $(x,y,z) = 0$, $\operatorname{rank}(0) = 0 \le 2$. Meanwhile $\operatorname{rank}(A_1) = 2$ over every field $K$, so $\operatorname{rk}_1(L_{\mathrm{skew3}}) = 2$.
   For the exact block-commutator identity, consider the unit-determinant block-row operation matrix
   $$U := \begin{pmatrix} I_d & 0 & 0 \\ 0 & I_d & 0 \\ X_3 & -X_2 & I_d \end{pmatrix}, \qquad \det(U) = 1.$$
   Multiplying $B = \begin{pmatrix} 0 & I_d & X_2 \\ -I_d & 0 & X_3 \\ -X_2 & -X_3 & 0 \end{pmatrix}$ on the left by $U$ gives
   $$U B = \begin{pmatrix} 0 & I_d & X_2 \\ -I_d & 0 & X_3 \\ 0 & 0 & X_3 X_2 - X_2 X_3 \end{pmatrix}.$$
   Since $\det \begin{pmatrix} 0 & I_d \\ -I_d & 0 \end{pmatrix} = \det(I_d) = 1$ (swap block rows $1 \leftrightarrow 2$ for sign $(-1)^d$, then scale block row $1$ by $-1$ for sign $(-1)^d$; product $(-1)^{2d} = +1$), block upper-triangularity yields $\det(B) = \det(U B) = \det([X_3, X_2])$.
   At $d = 2$, $X_2 = E_{12}$, $X_3 = E_{21}$ gives $[X_3, X_2] = E_{22} - E_{11} = \operatorname{diag}(-1, 1)$, so $\det(B) = -1 \neq 0$ over every field $K$. Thus $\operatorname{rank}(B) = 6$, and by Theorem 1.2:
   $$6 = \operatorname{rank}(B) \le 2 \cdot \operatorname{ncRank}(L_{\mathrm{skew3}}) \le 2 \cdot 3 = 6 \implies \operatorname{ncRank}(L_{\mathrm{skew3}}) = \operatorname{rk}_2(L_{\mathrm{skew3}}) = 3.$$
2. For arbitrary odd $n = 2k + 1$: every $M \in L_{\mathrm{alt}(2k+1)}$ defines an alternating bilinear form ($\forall v,\, v^\top M v = 0$, valid in $\operatorname{char} K = 2$ because the diagonal is zero!). Every alternating form has even rank (by induction splitting off a hyperbolic 2-plane $u, w$ with $u^\top M w \neq 0$ and restricting to $\{u, w\}^\perp$), hence $\operatorname{rank}(M) \le 2k$. The block-diagonal matrix $\bigoplus_{t=1}^k (E_{12} - E_{21}) \oplus (0)$ attains rank $2k$, so $\operatorname{rk}_1 = 2k$. At $d = 2$, choose $X_{2t-1, 2t} = I_2$ for $1 \le t \le k-1$, and on the final three coordinates $\{2k-1, 2k, 2k+1\}$ place the $L_{\mathrm{skew3}}$ witness $(I_2, E_{12}, E_{21})$ (all other $X_{ij} = 0$). The resulting $2n \times 2n$ blowup is block-diagonal with $(k-1)$ blocks of $\begin{pmatrix} 0 & I_2 \\ -I_2 & 0 \end{pmatrix}$ ($\det = 1$) and one $6 \times 6$ block ($\det = -1$), giving $\det = -1 \neq 0$ over every field $K$ and rank $2n = 2(2k+1)$. By Theorem 1.2, $\operatorname{rk}_2 = \operatorname{ncRank} = 2k + 1$. $\square$

*(Verified over both $\mathbb{Q}$ and $\mathbb{F}_2$ for $k = 1, 2, 3$ in `p2_verify_exact.py`, Suite 1.)*

---

### Theorem 1.5 (Modular Shrunk-Subspace Lattice, Unique $V_{\min}/V_{\max}$, Sharp Non-Distributivity, & Bipartite DM Collapse)

Let $\mathcal{L} \le \operatorname{Hom}_K(E, F)$ over **any field $K$** (finite or infinite), with $\dim E = q, \dim F = p$. Define the family of **optimal shrunk subspaces**:
$$\mathcal{O}(\mathcal{L}) := \{ V \le E \mid f_{\mathcal{L}}(V) = \operatorname{ncRank}(\mathcal{L}) \}.$$
Then:
1. **Submodularity:** For all $V_1, V_2 \le E$,
   $$f_{\mathcal{L}}(V_1 \sqcup V_2) + f_{\mathcal{L}}(V_1 \sqcap V_2) \le f_{\mathcal{L}}(V_1) + f_{\mathcal{L}}(V_2).$$
2. **Modular Sublattice & Exact Image Intersection:** $\mathcal{O}(\mathcal{L})$ is nonempty and closed under $\sqcup$ (`+`) and $\sqcap$ (`∩`), hence forms a **modular sublattice** of $\operatorname{Submodule} K\ E$. Moreover, for all $V_1, V_2 \in \mathcal{O}(\mathcal{L})$:
   $$\mathcal{L} \cdot (V_1 \sqcap V_2) = (\mathcal{L} \cdot V_1) \sqcap (\mathcal{L} \cdot V_2).$$
3. **Unique Extrema Over Arbitrary (Including Infinite) Fields:** $\mathcal{O}(\mathcal{L})$ contains a **unique minimum** $V_{\min} \in \mathcal{O}(\mathcal{L})$ ($\forall W \in \mathcal{O}(\mathcal{L}),\, V_{\min} \le W$) and a **unique maximum** $V_{\max} \in \mathcal{O}(\mathcal{L})$ ($\forall W \in \mathcal{O}(\mathcal{L}),\, W \le V_{\max}$).
4. **Sharpness (Modularity Cannot Be Strengthened to Distributivity):** For $\mathcal{L} = \operatorname{span}_K(I_2) \le M_2(K)$, every subspace $V \le K^2$ has $f_{\mathcal{L}}(V) = 2 = \operatorname{ncRank}(\mathcal{L})$, so $\mathcal{O}(\mathcal{L}) = \operatorname{Submodule} K\ (K^2)$ contains the non-distributive modular diamond $M_3 = \{\bot, \operatorname{span}(e_1), \operatorname{span}(e_2), \operatorname{span}(e_1 + e_2), \top\}$.
5. **Bipartite Dulmage–Mendelsohn Distributive Collapse:** For any bipartite graph $G \subseteq P \times Q$, let $\mathcal{L}_G := \operatorname{span}_K\{ E_{u,v} \mid (u,v) \in G \} \le M_{P \times Q}(K)$. Over every field $K$:
   $$\operatorname{ncRank}(\mathcal{L}_G) = \min_{S \subseteq Q} \big(|Q| - |S| + |N_G(S)|\big) = \nu(G) = \operatorname{rk}_1(\mathcal{L}_G),$$
   and restricting $\mathcal{O}(\mathcal{L}_G)$ to coordinate subspaces $K^S$ yields a **distributive sublattice** (generalizing classical Dulmage–Mendelsohn and `DMLatticeBridgeAndL4.DMSystem.IsTight`).

**Proof.**
1. Clearly $\mathcal{L} \cdot (V_1 \sqcup V_2) = (\mathcal{L} \cdot V_1) \sqcup (\mathcal{L} \cdot V_2)$ and $\mathcal{L} \cdot (V_1 \sqcap V_2) \le (\mathcal{L} \cdot V_1) \sqcap (\mathcal{L} \cdot V_2)$. By Grassmann's identity (`Submodule.finrank_sup_add_finrank_inf_eq`),
   $$\dim(\mathcal{L} \cdot (V_1 \sqcup V_2)) + \dim(\mathcal{L} \cdot (V_1 \sqcap V_2)) \le \dim((\mathcal{L} \cdot V_1) \sqcup (\mathcal{L} \cdot V_2)) + \dim((\mathcal{L} \cdot V_1) \sqcap (\mathcal{L} \cdot V_2)) = \dim(\mathcal{L} \cdot V_1) + \dim(\mathcal{L} \cdot V_2).$$
   Combining with $\dim(V_1 \sqcup V_2) + \dim(V_1 \sqcap V_2) = \dim V_1 + \dim V_2$ yields $f_{\mathcal{L}}(V_1 \sqcup V_2) + f_{\mathcal{L}}(V_1 \sqcap V_2) \le f_{\mathcal{L}}(V_1) + f_{\mathcal{L}}(V_2)$.
2. If $V_1, V_2 \in \mathcal{O}(\mathcal{L})$, then $f_{\mathcal{L}}(V_1 \sqcup V_2) \ge \operatorname{ncRank}(\mathcal{L})$ and $f_{\mathcal{L}}(V_1 \sqcap V_2) \ge \operatorname{ncRank}(\mathcal{L})$ while their sum is $\le 2 \operatorname{ncRank}(\mathcal{L})$. Hence equality holds throughout: both $V_1 \sqcup V_2$ and $V_1 \sqcap V_2$ lie in $\mathcal{O}(\mathcal{L})$, and $\dim(\mathcal{L} \cdot (V_1 \sqcap V_2)) = \dim((\mathcal{L} \cdot V_1) \sqcap (\mathcal{L} \cdot V_2))$. Since $\mathcal{L} \cdot (V_1 \sqcap V_2) \le (\mathcal{L} \cdot V_1) \sqcap (\mathcal{L} \cdot V_2)$ in a finite-dimensional space, equality of subspaces follows (`Submodule.eq_of_le_of_finrank_eq`). Modularity is inherited from `Submodule K E`.
3. Choose $V_{\min} \in \mathcal{O}(\mathcal{L})$ minimizing $\dim_K V \in \mathbb{N}$ (exists by well-ordering of $\mathbb{N}$). For any $W \in \mathcal{O}(\mathcal{L})$, $V_{\min} \sqcap W \in \mathcal{O}(\mathcal{L})$ satisfies $V_{\min} \sqcap W \le V_{\min}$ and $\dim(V_{\min} \sqcap W) \ge \dim V_{\min}$, hence $V_{\min} \sqcap W = V_{\min}$, i.e., $V_{\min} \le W$. Dually, choose $V_{\max} \in \mathcal{O}(\mathcal{L})$ maximizing $\dim_K V \in \{0, \dots, q\}$; for any $W \in \mathcal{O}(\mathcal{L})$, $V_{\max} \sqcup W \in \mathcal{O}(\mathcal{L})$ forces $V_{\max} \sqcup W = V_{\max}$, i.e., $W \le V_{\max}$.
4. Direct computation: $\operatorname{span}(e_1) \sqcap (\operatorname{span}(e_2) \sqcup \operatorname{span}(e_1+e_2)) = \operatorname{span}(e_1) \neq \bot = (\operatorname{span}(e_1) \sqcap \operatorname{span}(e_2)) \sqcup (\operatorname{span}(e_1) \sqcap \operatorname{span}(e_1+e_2))$.
5. **5-line RREF pivot degeneration:** Given any $V \le K^Q$ of dimension $k$, put a basis of $V$ in reduced row-echelon form and let $S \subseteq Q$ be its $k$ pivot columns ($|S| = \dim V$). For each $j \in S$, there is a vector $v^{(j)} \in V$ with $v^{(j)}_j = 1$. For every $u \in N_G(S)$, choose $j \in S$ with $(u, j) \in G$; then $E_{u,j} \in \mathcal{L}_G$ satisfies $E_{u,j} v^{(j)} = e_u \in \mathcal{L}_G \cdot V$. Thus $K^{N_G(S)} \le \mathcal{L}_G \cdot V$, so $\dim(\mathcal{L}_G \cdot V) \ge |N_G(S)|$, giving $f_{\mathcal{L}_G}(V) \ge |Q| - |S| + |N_G(S)| = f_{\mathcal{L}_G}(K^S)$. Hence the minimum is attained on coordinate subspaces (where König–Hall gives $\nu(G)$ and a matching witness achieves $\operatorname{rk}_1(\mathcal{L}_G) = \nu(G)$), and tight subsets $S \subseteq Q$ form a sublattice of $\mathcal{P}(Q)$, hence distributive. $\square$

*(Exhaustively verified over all 67 subspaces / 4489 pairs of $\mathbb{F}_2^4$, plus `M_3` and bipartite DM in Suite 2.)*

---

## Section 2: Exact Wong Sequences & Constructive Shrunk-Subspace Extraction (IQS Core Engine)

Let $\mathcal{L} \le \operatorname{Hom}_K(E, F)$ with $\dim E = q$, $\dim F = p$, and let $A \in \mathcal{L}$ be any base operator.

### Definitions (Precise IQS First & Second Wong Sequences)

- **Second Wong Sequence** (ascending in $F$):
  $$W_0(A, \mathcal{L}) := \bot = \{0\} \le F, \qquad W_{k+1}(A, \mathcal{L}) := \mathcal{L}\big(A^{-1}(W_k(A, \mathcal{L}))\big).$$
- **First Wong Sequence** (descending in $E$):
  $$U_0(A, \mathcal{L}) := \top = E, \qquad U_{k+1}(A, \mathcal{L}) := \mathcal{L}^{-1}\big(A(U_k(A, \mathcal{L}))\big) := \bigcap_{B \in \mathcal{L}} B^{-1}\big(A(U_k(A, \mathcal{L}))\big) = \{ v \in E \mid \mathcal{L} \cdot v \le A(U_k) \}.$$

> **Critical Precision Note:** One must use $\mathcal{L}^{-1}(A(U_k))$ rather than $A^{-1}(\mathcal{L}(U_k))$ for the First Wong Sequence when $A \in \mathcal{L}$, because $A \in \mathcal{L}$ implies $A(E) \le \mathcal{L}(E)$ and hence $A^{-1}(\mathcal{L}(E)) = E$ identically! With the true IQS definition $U_{k+1} = \mathcal{L}^{-1}(A(U_k))$, $(U_k)$ is genuinely descending, satisfies exact orthogonal duality with $W_k(A^\top, \mathcal{L}^\top)$, and constructively extracts $V_{\max}(\mathcal{L})$.

---

### Theorem 2.1 (Monotonicity, Stabilization, & Exact Orthogonal Duality)

Over every field $K$:
1. **Second Wong Sequence:** $W_0 \le W_1 \le \dots \le W_p = W_{p+1}$, and $W_k = W_{k+1} \implies \forall m \ge k,\, W_m = W_k$. Moreover, if $W_p \le \operatorname{im}(A)$, stabilization already occurs at step $r = \operatorname{rank}(A)$: $W_r = W_{r+1}$.
2. **First Wong Sequence:** $E = U_0 \ge U_1 \ge \dots \ge U_q = U_{q+1}$, and $U_k = U_{k+1} \implies \forall m \ge k,\, U_m = U_k$.
3. **Exact Orthogonal Duality (Matrix Spaces $E = K^Q, F = K^P$):** For every $k \in \mathbb{N}$,
   $$\big(U_k(A, \mathcal{L})\big)^\perp = W_k(A^\top, \mathcal{L}^\top).$$

**Proof.**
1. Induction on $k$: $W_0 = \bot \le W_1$, and $W_k \le W_{k+1} \implies A^{-1}(W_k) \le A^{-1}(W_{k+1}) \implies W_{k+1} \le W_{k+2}$. Fixed-point persistence is immediate from the recurrence. If $W_p \neq W_{p+1}$, then $W_0 < W_1 < \dots < W_{p+1}$ strictly increases `finrank` at every step, yielding $\dim W_{p+1} \ge p + 1 > \dim F$, impossible. (When $W_p \le \operatorname{im} A$, all $W_k \le \operatorname{im} A$ have $\dim \le r$, yielding $W_r = W_{r+1}$.)
2. Dual induction: $U_1 \le \top = U_0$, and $U_{k+1} \le U_k \implies A(U_{k+1}) \le A(U_k) \implies \mathcal{L}^{-1}(A(U_{k+1})) \le \mathcal{L}^{-1}(A(U_k))$. Strict descent cannot exceed $q = \dim E$ steps, so $U_q = U_{q+1}$.
3. Induction on $k$, using the two exact dot-product identities valid over every field $K$:
   $(B(S))^\perp = (B^\top)^{-1}(S^\perp)$ and $(B^{-1}(T))^\perp = B^\top(T^\perp)$ (checked by inclusion + exact `finrank` equality $\dim(B^{-1}(T)) = q - \operatorname{rank}(B) + \dim(T \cap \operatorname{im} B)$).
   - Base $k = 0$: $U_0^\perp = (K^Q)^\perp = \{0\} = W_0(A^\top, \mathcal{L}^\top)$.
   - Step $k \to k+1$:
     $$U_{k+1}^\perp = \left(\bigcap_{B \in \mathcal{L}} B^{-1}(A(U_k))\right)^\perp = \bigsqcup_{B \in \mathcal{L}} B^\top\big((A(U_k))^\perp\big) = \mathcal{L}^\top\big((A^\top)^{-1}(U_k^\perp)\big) = \mathcal{L}^\top\big((A^\top)^{-1}(W_k(A^\top, \mathcal{L}^\top))\big) = W_{k+1}(A^\top, \mathcal{L}^\top). \quad \square$$

---

### Theorem 2.2 (IQS Exact Rank-Certificate / Shrunk-Subspace Dichotomy & Canonical $V_{\min}/V_{\max}$ Extraction)

Let $\mathcal{L} \le \operatorname{Hom}_K(E, F)$ ($\dim E = q, \dim F = p$) over **any field $K$**, and let $A \in \mathcal{L}$ have $\operatorname{rank}(A) = r$. Then the following **four** statements are **equivalent**:

1. $\operatorname{rank}(A) = \operatorname{ncRank}(\mathcal{L})$ (i.e., $A$ achieves the noncommutative rank of $\mathcal{L}$);
2. $W_p(A, \mathcal{L}) \le \operatorname{im}(A)$;
3. $\ker(A) \le U_q(A, \mathcal{L})$;
4. $W_q(A^\top, \mathcal{L}^\top) \le \operatorname{im}(A^\top)$ (when $E = K^Q, F = K^P$).

Moreover, whenever any (hence all) of (1)–(4) hold:
- **$V_{\mathrm{second}} := A^{-1}(W_p(A, \mathcal{L})) = V_{\min}(\mathcal{L})$** (constructively extracts the **unique minimum** optimal shrunk subspace);
- **$V_{\mathrm{first}} := U_q(A, \mathcal{L}) = V_{\max}(\mathcal{L})$** (constructively extracts the **unique maximum** optimal shrunk subspace);
- In particular, both satisfy $\dim(\mathcal{L} \cdot V) = \dim V - (q - r)$, so in the square case $p = q = n$ with $r < n$, $\dim(\mathcal{L} \cdot V) = \dim V - (n - r) < \dim V$ explicitly certifies $\operatorname{ncRank}(\mathcal{L}) \le r$.

**Proof.**
- **$(2) \implies (1)$ and $A^{-1}(W_p) \in \mathcal{O}(\mathcal{L})$:** Assume $W_p \le \operatorname{im}(A)$ and set $V := A^{-1}(W_p)$. By stabilization (Theorem 2.1), $\mathcal{L} \cdot V = \mathcal{L}(A^{-1}(W_p)) = W_{p+1} = W_p$. Restricting $A$ to $V$: $\ker(A|_V) = \ker A$ (since $A v = 0 \in W_p \implies v \in V$) and $\operatorname{im}(A|_V) = W_p \cap \operatorname{im}(A) = W_p$ (since $W_p \le \operatorname{im}(A)$). Rank-nullity on $A|_V$ yields
  $$\dim V = \dim \ker A + \dim W_p = (q - r) + \dim(\mathcal{L} \cdot V) \implies f_{\mathcal{L}}(V) = q - \dim V + \dim(\mathcal{L} \cdot V) = r.$$
  Since $r = \operatorname{rank}(A) \le \operatorname{rk}_1(\mathcal{L}) \le \operatorname{ncRank}(\mathcal{L}) \le f_{\mathcal{L}}(V) = r$, we get $\operatorname{rank}(A) = \operatorname{ncRank}(\mathcal{L})$ and $V \in \mathcal{O}(\mathcal{L})$.
- **$(3) \implies (1)$ and $U_q \in \mathcal{O}(\mathcal{L})$:** Assume $\ker A \le U_q$ and set $V := U_q$. Stabilization $U_q = U_{q+1} = \mathcal{L}^{-1}(A(U_q))$ gives $\mathcal{L} \cdot V \le A(V)$ (hence $= A(V)$ since $A \in \mathcal{L}$). Since $\ker A \le V$, rank-nullity on $A|_V$ gives $\dim(\mathcal{L} \cdot V) = \dim(A(V)) = \dim V - \dim \ker A = \dim V - (q - r)$, so $f_{\mathcal{L}}(V) = r$, forcing $\operatorname{rank}(A) = \operatorname{ncRank}(\mathcal{L})$ and $U_q \in \mathcal{O}(\mathcal{L})$.
- **$(1) \implies (2)$ and $A^{-1}(W_p) = V_{\min}(\mathcal{L})$, AND $(1) \implies (3)$ and $U_q = V_{\max}(\mathcal{L})$:** Assume $\operatorname{rank}(A) = \operatorname{ncRank}(\mathcal{L}) = r$, and let $V \in \mathcal{O}(\mathcal{L})$ be **arbitrary**. By rank-nullity on $A|_V$ and $A \in \mathcal{L}$,
  $$r = \operatorname{rank}(A) \le q - \dim V + \dim(A(V)) \le q - \dim V + \dim(\mathcal{L} \cdot V) = f_{\mathcal{L}}(V) = r.$$
  Hence equality holds in BOTH inequalities: $\dim(V \cap \ker A) = \dim \ker A$ (so **$\ker A \le V$**) AND **$\mathcal{L} \cdot V = A(V)$**!
  - By induction on $k$: $W_0 = \{0\} \le A(V)$; if $W_k \le A(V)$, then $A^{-1}(W_k) \le A^{-1}(A(V)) = V + \ker A = V$, so $W_{k+1} = \mathcal{L}(A^{-1}(W_k)) \le \mathcal{L}(V) = A(V) \le \operatorname{im}(A)$. Hence $W_p \le \operatorname{im}(A)$ (proving (2)) AND $A^{-1}(W_p) \le V$ for every $V \in \mathcal{O}(\mathcal{L})$, so $A^{-1}(W_p) = V_{\min}(\mathcal{L})$.
  - By induction on $k$: $V \le E = U_0$; if $V \le U_k$, then $\mathcal{L}(V) = A(V) \le A(U_k)$, so $V \le \mathcal{L}^{-1}(A(U_k)) = U_{k+1}$. Hence $V \le U_q$ for every $V \in \mathcal{O}(\mathcal{L})$, giving $\ker A \le V \le U_q$ (proving (3)) AND $U_q = V_{\max}(\mathcal{L})$.
- **$(3) \iff (4)$:** Immediate from Theorem 2.1(3) by taking $(\cdot)^\perp$, since $\operatorname{im}(A^\top) = (\ker A)^\perp$. $\square$

---

### Theorem 2.3 (Unconditional Field-Free Constructive Blowup Rank-Augmentation)

Let $\mathcal{L} \le M_{P \times Q}(K)$ be spanned by $A_1, \dots, A_m$ over **any field $K$** (including $\mathbb{F}_2$!), and let $A \in \mathcal{L}$ have $\operatorname{rank}(A) = r$.

1. **Wong-Tree Strictly-Upper-Triangular Witness Lemma:** For every $k \in \mathbb{N}$ and every $w \in W_k(A, \mathcal{L})$, there exist $d \ge 1$, a block upper-triangular blowup
   $$M = A \otimes I_d + \sum_{i=1}^m A_i \otimes N_i \in \mathcal{L} \otimes M_d(K)$$
   with every $N_i \in M_d(K)$ strictly upper triangular, and a block vector $x = (x_0, x_1, \dots, x_{d-1}) \in E^d$ with **$x_0 = 0$** such that
   $$M x = (w, 0, \dots, 0)^\top \in F^d.$$
2. **Strict Blowup Augmentation:** If $W_p(A, \mathcal{L}) \not\le \operatorname{im}(A)$ (equivalently $\operatorname{rank}(A) < \operatorname{ncRank}(\mathcal{L})$), picking any $w \in W_p \setminus \operatorname{im}(A)$ produces an explicit block upper-triangular blowup $M \in \mathcal{L} \otimes M_d(K)$ satisfying
   $$\operatorname{rank}(M) \ge d \cdot \operatorname{rank}(A) + 1 > d \cdot \operatorname{rank}(A).$$
3. **Depth-1 Commutative Augmentation vs. All-Depth Noncommutative Dichotomy:** If $W_1(A, \mathcal{L}) \not\le \operatorname{im}(A)$ and $|K| > r$, then $\exists B \in \mathcal{L},\, \exists t \in K$ with $\operatorname{rank}(A + t B) \ge r + 1$. Consequently, over $|K| > r$:
   - Commutative rank maximality ($\operatorname{rank}(A) = \operatorname{rk}_1(\mathcal{L})$) guarantees only **$W_1(A, \mathcal{L}) \le \operatorname{im}(A)$** (e.g., on $L_{\mathrm{skew3}}$ with $A = A_1$, $W_1 = \operatorname{im}(A_1)$ holds while $W_2 = K^3 \not\le \operatorname{im}(A_1)$);
   - Noncommutative rank maximality ($\operatorname{rank}(A) = \operatorname{ncRank}(\mathcal{L})$) is equivalent to **$W_p(A, \mathcal{L}) \le \operatorname{im}(A)$**.
4. **Fixed-Point Optimality Corollary:** If $A \in \mathcal{L} \otimes M_{d_0}(K)$ attains $\operatorname{rank}(A)/d_0 = \sup_{d \ge 1} \operatorname{rk}_d(\mathcal{L})$, then $\operatorname{rank}(A) = d_0 \cdot \operatorname{ncRank}(\mathcal{L})$.

**Proof.**
1. **Induction on $k$:**
   - Base $k = 0$: $w = 0$; take $d = 1$, $M = (A)$, $x = (0)$. Clearly $x_0 = 0$ and $M x = (0)$.
   - Step $k \to k + 1$: Write $w = \sum_{j=1}^s B_j v_j$ with $B_j \in \mathcal{L}$ and $u_j := A v_j \in W_k$. By IH on each $u_j$, obtain strictly-upper-triangular blowups $M^{(j)} \in \mathcal{L} \otimes M_{d_j}(K)$ (diagonal blocks $A$) and vectors $x^{(j)} \in E^{d_j}$ with $(x^{(j)})_0 = 0$ and $M^{(j)} x^{(j)} = (u_j, 0, \dots, 0)^\top$. Set $d := 1 + \sum_{j=1}^s d_j$ and form
     $$M := \begin{pmatrix} A & (B_1, 0, \dots, 0) & \cdots & (B_s, 0, \dots, 0) \\ 0 & M^{(1)} & \cdots & 0 \\ \vdots & \vdots & \ddots & \vdots \\ 0 & 0 & \cdots & M^{(s)} \end{pmatrix}, \qquad x := \Big(0,\; (v_1, 0, \dots, 0) - x^{(1)},\; \dots,\; (v_s, 0, \dots, 0) - x^{(s)}\Big)^\top.$$
     Because $(x^{(j)})_0 = 0$, the top entry of chunk $j$ in $x$ is $v_j - 0 = v_j$, so $(M x)_0 = A(0) + \sum_{j=1}^s B_j v_j = w$. Because $M^{(j)}$ is block upper-triangular with $(M^{(j)})_{0,0} = A$, $M^{(j)}(v_j, 0, \dots, 0)^\top = (A v_j, 0, \dots, 0)^\top = (u_j, 0, \dots, 0)^\top = M^{(j)} x^{(j)}$, so $(M x)_{\text{chunk } j} = 0$. Finally $x_0 = 0$.
2. Write $M = \begin{pmatrix} A & C \\ 0 & M' \end{pmatrix}$ where $M'$ is block upper-triangular with $d - 1$ diagonal blocks equal to $A$. For any block upper-triangular matrix $T = \begin{pmatrix} T_1 & C \\ 0 & T_2 \end{pmatrix}$, projecting $\operatorname{im}(T)$ to the second factor gives $\operatorname{rank}(T) = \dim(\operatorname{im}(T) \cap (F_1 \times \{0\})) + \operatorname{rank}(T_2) \ge \operatorname{rank}(T_1) + \operatorname{rank}(T_2)$. By induction, $\operatorname{rank}(M') \ge (d-1) r$. At the top split, $\operatorname{im}(M) \cap (F \times \{0\})$ contains both $\operatorname{im}(A) \times \{0\}$ and $(w, 0) = M x$ with $w \notin \operatorname{im}(A)$, so its dimension is $\ge r + 1$. Thus $\operatorname{rank}(M) \ge (r + 1) + (d - 1) r = d r + 1$.
3. If $W_1 = \mathcal{L}(\ker A) \not\le \operatorname{im}(A)$, pick $B \in \mathcal{L}$ and $v_0 \in \ker A$ with $B v_0 \notin \operatorname{im}(A)$. In bases where $A = \operatorname{diag}(I_r, 0)$, $v_0 = e_{r+1}$, and $(B v_0)_{r+1} = b \neq 0$, the leading $(r+1) \times (r+1)$ minor of $A + t B$ is $p(t) = t \cdot (b + t q(t)) \in K[t]$ with $\deg(b + t q(t)) \le r$ and constant term $b \neq 0$. For $|K| > r$, some $t \in K^\times$ gives $p(t) \neq 0$, hence $\operatorname{rank}(A + t B) \ge r + 1$.
4. Apply Theorem 1.3 ($\operatorname{ncRank}(\mathcal{L} \otimes M_{d_0}(K)) = d_0 \operatorname{ncRank}(\mathcal{L})$) and Part 2 to $A \in \mathcal{L} \otimes M_{d_0}(K)$: if $\operatorname{rank}(A) < d_0 \operatorname{ncRank}(\mathcal{L})$, we construct $M \in \mathcal{L} \otimes M_{d_0 d_1}(K)$ with $\operatorname{rank}(M)/(d_0 d_1) \ge \operatorname{rank}(A)/d_0 + 1/(d_0 d_1)$, contradicting maximality. $\square$

*(Verified constructively on `L_skew3` giving $d = 3$, $\operatorname{rank} = 7 > 6$ over both $\mathbb{Q}$ and $\mathbb{F}_2$, plus a depth-3 multi-branch test $d = 4$, $\operatorname{rank} = 13 > 12$, in Suite 3.)*

---

## Section 3: Gurvits Operator Scaling, Capacity, & King's Quiver Semi-Invariants

### 3A. Gurvits Operator Scaling & Capacity

#### Theorem 3.1 (Exact Trace-SOS Identity, Full `ncRank`, & Kempf–Ness Polystability Over Any Ordered Field $K$)

Let $K$ be any **linearly ordered field** (e.g., $\mathbb{Q}$ or $\mathbb{R}$; no square roots required!). Let $A_1, \dots, A_m \in M_n(K)$ be **doubly stochastic**:
$$\sum_{i=1}^m A_i A_i^\top = I_n \qquad \text{and} \qquad \sum_{i=1}^m A_i^\top A_i = I_n.$$
Then for **every** subspace $V \le K^n$ (setting $W := \mathcal{L} \cdot V$, and letting $P_V, P_W \in M_n(K)$ be the exact Gram–Schmidt orthogonal projections onto $V, W$):
1. **Exact Sum-of-Squares Identity:**
   $$\dim_K W - \dim_K V = \sum_{i=1}^m \big\| P_W A_i (I_n - P_V) \big\|_F^2 = \sum_{i=1}^m \operatorname{tr}\!\Big( P_W A_i (I_n - P_V) A_i^\top P_W \Big) \ge 0.$$
2. **Gurvits Doubly-Stochastic Full-Rank Theorem:** $\operatorname{ncRank}(\operatorname{span}(A_1, \dots, A_m)) = n$.
3. **Kempf–Ness Polystable Orthogonal Splitting:** $\dim W = \dim V \iff \forall i,\, P_W A_i (I_n - P_V) = 0 \iff \forall i,\, A_i(V^\perp) \le W^\perp$. In particular, every tight subspace $V \in \mathcal{O}(\mathcal{L})$ splits $\mathcal{L}$ orthogonally and satisfies $V^\perp \in \mathcal{O}(\mathcal{L})$.

**Proof (5 lines).**
Since $K$ is linearly ordered, the dot product on $K^n$ is anisotropic ($u \neq 0 \implies \langle u, u \rangle > 0$), so Gram–Schmidt without square roots produces an orthogonal basis $u_1, \dots, u_k$ of $V$, and $P_V := \sum_{r=1}^k \langle u_r, u_r \rangle^{-1} u_r u_r^\top \in M_n(K)$ satisfies $P_V^\top = P_V = P_V^2$, $\operatorname{im}(P_V) = V$, and $\operatorname{tr}(P_V) = \dim V$ (similarly for $P_W$). Since $A_i(V) \le W$, we have $P_W A_i P_V = A_i P_V$. Using cyclicity of trace and $P_V = P_V^2$:
$$\dim V = \operatorname{tr}(P_V) = \sum_{i=1}^m \operatorname{tr}(A_i^\top A_i P_V^2) = \sum_{i=1}^m \operatorname{tr}(P_V A_i^\top P_W A_i P_V) = \sum_{i=1}^m \operatorname{tr}(P_W A_i P_V A_i^\top P_W).$$
Meanwhile,
$$\dim W = \operatorname{tr}(P_W) = \operatorname{tr}\!\left(P_W \left(\sum_{i=1}^m A_i A_i^\top\right) P_W\right) = \sum_{i=1}^m \operatorname{tr}(P_W A_i I_n A_i^\top P_W).$$
Subtracting and using $I_n - P_V = (I_n - P_V)(I_n - P_V)^\top$ yields
$$\dim W - \dim V = \sum_{i=1}^m \operatorname{tr}\!\big(B_i B_i^\top\big) = \sum_{i=1}^m \|B_i\|_F^2 \ge 0, \qquad B_i := P_W A_i (I_n - P_V).$$
Thus $\dim W \ge \dim V$ for all $V$, proving $\operatorname{ncRank}(\mathcal{L}) = n$. In an ordered field, a sum of squares vanishes iff every term vanishes: $\dim W = \dim V \iff \forall i,\, P_W A_i P_{V^\perp} = 0 \iff \forall i,\, A_i(V^\perp) \le W^\perp$, which implies $\dim(\mathcal{L} \cdot V^\perp) \le n - \dim W = \dim V^\perp \le \dim(\mathcal{L} \cdot V^\perp)$, so $V^\perp \in \mathcal{O}(\mathcal{L})$. $\square$

---

#### Theorem 3.2 (Quantitative Rectangular Scaling & Gurvits's Exact $\varepsilon$-Stopping Threshold)

Let $A_1, \dots, A_m \in M_{p \times q}(K)$ over a linearly ordered field $K$, and suppose invertible $C \in GL_p(K), D \in GL_q(K)$ and scalars $\alpha, \beta > 0$ make $\widetilde{A}_i := C A_i D$ satisfy (in Loewner PSD order)
$$\sum_{i=1}^m \widetilde{A}_i^\top \widetilde{A}_i \succeq \alpha I_q \qquad \text{and} \qquad \sum_{i=1}^m \widetilde{A}_i \widetilde{A}_i^\top \preceq \beta I_p.$$
Then:
1. For every subspace $V \le K^q$, $\beta \cdot \dim(\mathcal{L} \cdot V) \ge \alpha \cdot \dim V$.
2. When $\alpha \le \beta$, $\operatorname{ncRank}(\mathcal{L}) \ge \lceil (\alpha / \beta) q \rceil$.
3. **Gurvits Exact $\varepsilon$-Stopping Criterion ($p = q = n$):** If $\alpha = 1 - \varepsilon$ and $\beta = 1 + \varepsilon$ with **$0 \le \varepsilon < \frac{1}{2n - 1}$**, then **$\operatorname{ncRank}(\mathcal{L}) = n$** exactly!

**Proof.**
Replacing $\mathcal{L}$ by $C \mathcal{L} D$ preserves `ncRank`. Repeating the 4-line trace chain of Theorem 3.1:
$$\alpha \dim \widetilde{V} = \operatorname{tr}(\alpha P_{\widetilde{V}}) \le \sum_i \operatorname{tr}(P_{\widetilde{V}} \widetilde{A}_i^\top \widetilde{A}_i P_{\widetilde{V}}) = \sum_i \operatorname{tr}(P_{\widetilde{W}} \widetilde{A}_i P_{\widetilde{V}} \widetilde{A}_i^\top P_{\widetilde{W}}) \le \sum_i \operatorname{tr}(P_{\widetilde{W}} \widetilde{A}_i \widetilde{A}_i^\top P_{\widetilde{W}}) \le \beta \dim \widetilde{W}.$$
For $p = q = n$ and $\varepsilon < \frac{1}{2n-1}$, we have $\frac{1-\varepsilon}{1+\varepsilon} \cdot n > n - 1$, so for every $V \le K^n$ with $1 \le \dim V \le n$, $\dim(\mathcal{L} \cdot V) \ge \frac{1-\varepsilon}{1+\varepsilon} \dim V > \dim V - 1$; integrality forces $\dim(\mathcal{L} \cdot V) \ge \dim V$, i.e., $\operatorname{ncRank}(\mathcal{L}) = n$. $\square$

---

#### Theorem 3.3 (Gurvits Operator Capacity Master Theorem over $\mathbb{R}$)

For $A_1, \dots, A_m \in M_n(\mathbb{R})$, define the completely positive map $T(X) := \sum_{i=1}^m A_i X A_i^\top$ and its **Operator Capacity**
$$\operatorname{cap}(T) := \inf_{X \succ 0} \frac{\det(T(X))}{\det(X)}.$$
Then:
1. **Shrunk-Subspace Capacity Vanishing:** If $V \le \mathbb{R}^n$ has $\dim V = c > a = \dim(\mathcal{L} \cdot V)$, then with $X_\varepsilon := \varepsilon^{-1} P_V + P_{V^\perp} \succ 0$ and $C := \sum_i \|A_i\|_F^2$, for every $\varepsilon \in (0, 1]$:
   $$\frac{\det(T(X_\varepsilon))}{\det(X_\varepsilon)} \le \varepsilon^{c - a} \left(\frac{C}{n}\right)^n \xrightarrow{\varepsilon \to 0^+} 0, \qquad \text{hence } \operatorname{cap}(T) = 0.$$
2. **Doubly-Stochastic Capacity Equals $1$ (6-Line Spectral-Jensen Proof):** If $T(I_n) = I_n$ and $T^*(I_n) = I_n$, then $\det(T(X)) \ge \det(X)$ for every $X \succ 0$, hence $\operatorname{cap}(T) = 1$.
3. **Scaling Covariance & Strict Sinkhorn Monotonicity:** For any $C, D \in GL_n(\mathbb{R})$, $\widetilde{T}(X) := C T(D X D^\top) C^\top$ satisfies $\operatorname{cap}(\widetilde{T}) = (\det C)^2 (\det D)^2 \operatorname{cap}(T)$. Consequently, left normalization $A_i \mapsto T(I)^{-1/2} A_i$ after right normalization $T^*(I) = I$ multiplies $\operatorname{cap}(T)$ by $\det(T(I))^{-1} \ge 1$ (strictly $> 1$ unless $T(I) = I$, by AM-GM on $\operatorname{tr}(T(I)) = \operatorname{tr}(T^*(I)) = n$).
4. **Exact Algebraic Blowup Lower Bound on Capacity:** For any $d \ge 1$ and any $X_1, \dots, X_m \in M_d(\mathbb{R})$ with $B := \sum_{i=1}^m A_i \otimes X_i$:
   $$\operatorname{cap}(T) \ge \frac{|\det(B)|^{2/d}}{\lambda_{\max}\!\left(\sum_{i=1}^m X_i^\top X_i\right)^n} \ge \frac{|\det(B)|^{2/d}}{\left(\sum_{i=1}^m \|X_i\|_F^2\right)^n}.$$
   In particular, any full-rank $d$-blowup certifies $\operatorname{cap}(T) > 0$ (and hence $\operatorname{ncRank}(\mathcal{L}) = n$).

**Proof.**
1. Set $D_\varepsilon := \varepsilon^{1/2} P_W + P_{W^\perp}$ ($\det(D_\varepsilon)^2 = \varepsilon^a$, $\det(X_\varepsilon) = \varepsilon^{-c}$). Since $A_i(V) \le W$, $P_V A_i^\top P_{W^\perp} = 0$, so
   $$X_\varepsilon^{1/2} A_i^\top D_\varepsilon = P_V A_i^\top P_W + P_{V^\perp} A_i^\top (\varepsilon^{1/2} P_W + P_{W^\perp}).$$
   All $\varepsilon^{-1/2}$ poles cancel! For $\varepsilon \in (0, 1]$, $\operatorname{tr}(D_\varepsilon T(X_\varepsilon) D_\varepsilon) = \sum_i \|X_\varepsilon^{1/2} A_i^\top D_\varepsilon\|_F^2 \le \sum_i \|A_i\|_F^2 = C$. By AM-GM on eigenvalues of the PSD matrix $D_\varepsilon T(X_\varepsilon) D_\varepsilon$, $\det(D_\varepsilon T(X_\varepsilon) D_\varepsilon) \le (C/n)^n$, yielding $\det(T(X_\varepsilon))/\det(X_\varepsilon) = \varepsilon^{c-a} \det(D_\varepsilon T(X_\varepsilon) D_\varepsilon) \le \varepsilon^{c-a}(C/n)^n$.
2. Let $X = \sum_{j=1}^n \lambda_j u_j u_j^\top$ and $Y = T(X) = \sum_{k=1}^n \mu_k v_k v_k^\top$ be orthonormal spectral decompositions ($\lambda_j, \mu_k > 0$). Define $M_{kj} := \sum_{i=1}^m \langle v_k, A_i u_j \rangle^2 \ge 0$. Then:
   - $\sum_j M_{kj} = \langle v_k, T(I_n) v_k \rangle = 1$,
   - $\sum_k M_{kj} = \langle u_j, T^*(I_n) u_j \rangle = 1$,
   - $\mu_k = \langle v_k, T(X) v_k \rangle = \sum_j M_{kj} \lambda_j$.
   By concavity of $\log$ on each row $k$: $\log \mu_k = \log(\sum_j M_{kj} \lambda_j) \ge \sum_j M_{kj} \log \lambda_j$. Summing over $k$ and using $\sum_k M_{kj} = 1$ gives $\log \det(T(X)) \ge \log \det(X)$, so $\det(T(X)) \ge \det(X)$ for all $X \succ 0$. Equality at $X = I_n$ gives $\operatorname{cap}(T) = 1$.
3. Substitution $Y = D X D^\top$ gives $\det(\widetilde{T}(X))/\det(X) = (\det C)^2(\det D)^2 \det(T(Y))/\det(Y)$.
4. Factor $B (Y^{1/2} \otimes I_d) = \mathcal{A}_Y \mathcal{X}$, where $\mathcal{A}_Y = [A_1 Y^{1/2} \otimes I_d \mid \cdots \mid A_m Y^{1/2} \otimes I_d]$ and $\mathcal{X} = [I_n \otimes X_1^\top \mid \cdots \mid I_n \otimes X_m^\top]^\top$. Then $\mathcal{A}_Y \mathcal{A}_Y^\top = T(Y) \otimes I_d$ and $\mathcal{X}^\top \mathcal{X} = I_n \otimes (\sum_i X_i^\top X_i) \preceq \lambda I_{nd}$ where $\lambda = \lambda_{\max}(\sum_i X_i^\top X_i)$. Since $\mathcal{X} \mathcal{X}^\top$ and $\mathcal{X}^\top \mathcal{X}$ share nonzero eigenvalues, $\mathcal{X} \mathcal{X}^\top \preceq \lambda I$, whence
   $$B (Y \otimes I_d) B^\top = \mathcal{A}_Y (\mathcal{X} \mathcal{X}^\top) \mathcal{A}_Y^\top \preceq \lambda \cdot \big(T(Y) \otimes I_d\big).$$
   Taking determinants yields $(\det B)^2 (\det Y)^d \le \lambda^{nd} (\det T(Y))^d$; dividing by $(\det Y)^d$ and taking $d$-th roots gives $\det(T(Y))/\det(Y) \ge |\det B|^{2/d} / \lambda^n$ for all $Y \succ 0$. $\square$

*(On $L_{\mathrm{skew3}}$: our $d = 2$ witness gives $\operatorname{cap}(T_{\mathrm{skew3}}) \ge 1^{2/2}/2^3 = 1/8 > 0$, while doubly-stochastic rescaling $T(I) = 2 I$ gives exact $\operatorname{cap}(T_{\mathrm{skew3}}) = 2^3 = 8$; verified in Suite 4.)*

---

### 3B. Directed Quivers, Slope Stability, & Quiver Semi-Invariants (King 1994 / Schofield 1991 / Derksen–Weyman 2000)

Let $Q = (Q_0, Q_1, t, h)$ be any finite directed quiver, $\alpha : Q_0 \to \mathbb{N}$ a dimension vector, and $\theta : Q_0 \to \mathbb{Z}$ a weight vector with $\theta \cdot \alpha := \sum_{v \in Q_0} \theta(v) \alpha(v) = 0$. A representation $M \in \operatorname{Rep}_K(Q, \alpha)$ assigns $M_v = K^{\alpha(v)}$ and $M_a : M_{t(a)} \to M_{h(a)}$. A subrepresentation $N \le M$ satisfies $M_a(N_{t(a)}) \le N_{h(a)}$ for all $a \in Q_1$. $M$ is **$\theta$-semistable** iff $\forall N \le M,\, \theta \cdot \underline{\dim}(N) \le 0$.

#### Theorem 3.4 (Unified Quiver Semistability, Schofield Semi-Invariants, & King's Criterion)

Over **any field $K$**:
1. **Exact Kronecker Dictionary:** On the $m$-arrow Kronecker quiver $K_m$ ($Q_0 = \{1, 2\}$, $m$ arrows $1 \to 2$) with $\alpha = (q, p)$ and $\theta = (p, -q)$, $M_A$ is $\theta$-semistable $\iff \forall V \le K^q,\, p \dim V \le q \dim(\mathcal{L}_A \cdot V)$. For $p = q = n$ and $\theta = (1, -1)$:
   $$M_A \text{ is } (1, -1)\text{-semistable} \iff \operatorname{ncRank}(\mathcal{L}_A) = n.$$
2. **Modular Lattice of Maximally Destabilizing / Tight Subrepresentations:** For any $Q, \alpha, \theta$ ($\theta \cdot \alpha = 0$) and $M \in \operatorname{Rep}_K(Q, \alpha)$, let $\Delta_\theta(M) := \max_{N \le M} \theta \cdot \underline{\dim}(N) \ge 0$. Because $\theta \cdot \underline{\dim}(N_1 \sqcup N_2) + \theta \cdot \underline{\dim}(N_1 \sqcap N_2) = \theta \cdot \underline{\dim}(N_1) + \theta \cdot \underline{\dim}(N_2)$, the family $\mathcal{M}_\theta(M) := \{ N \le M \mid \theta \cdot \underline{\dim}(N) = \Delta_\theta(M) \}$ is a **modular sublattice** of $\operatorname{Subrep}(M)$ with unique minimum $N_{\min}$ and unique maximum $N_{\max}$.
3. **Schofield–Derksen–Weyman Determinantal Semi-Invariant (`d^R_M`):** For any auxiliary representation $R$ of dimension vector $\beta : Q_0 \to \mathbb{N}$ satisfying the Euler–Ringel orthogonality condition
   $$\langle \beta, \alpha \rangle_Q := \sum_{v \in Q_0} \beta(v) \alpha(v) - \sum_{a \in Q_1} \beta(t(a)) \alpha(h(a)) = \theta_\beta \cdot \alpha = 0, \qquad \theta_\beta(v) := \beta(v) - \sum_{a : h(a) = v} \beta(t(a)),$$
   define the square canonical map
   $$d^R_M : \bigoplus_{v \in Q_0} \operatorname{Hom}_K(R_v, M_v) \longrightarrow \bigoplus_{a \in Q_1} \operatorname{Hom}_K(R_{t(a)}, M_{h(a)}), \qquad \big(d^R_M(\phi)\big)_a := M_a \circ \phi_{t(a)} - \phi_{h(a)} \circ R_a.$$
   Then:
   - **Exact Semi-Invariance:** For every $g = (g_v) \in GL(\alpha) = \prod_v GL_{\alpha(v)}(K)$,
     $$\det\!\left(d^R_{g \cdot M}\right) = \left(\prod_{v \in Q_0} (\det g_v)^{-\theta_\beta(v)}\right) \det\!\left(d^R_M\right).$$
   - **4-Line Certification of $\theta_\beta$-Semistability:** If $\det(d^R_M) \neq 0$, then **$M$ is $\theta_\beta$-semistable**!
   - **Exact Kronecker-Blowup Identification:** On $K_m$ with $\alpha = (n, n)$ and $\beta = (d, (m - 1)d)$ (so $\theta_\beta = d \cdot (1, -1)$), whenever $[R_1 \mid \cdots \mid R_m] \in M_{(m-1)d \times md}(K)$ has full row rank with right-kernel spanned by $[X_1^\top; \cdots; X_m^\top]$ ($\sum_i R_i X_i^\top = 0$), there is a nonzero constant $c(R) \in K^\times$ depending only on $R$ such that
     $$\det\!\left(d^R_M\right) = c(R) \cdot \det\!\left(\sum_{i=1}^m A_i \otimes X_i\right).$$
4. **King's Universal Hilbert–Mumford Necessity (Pure Polynomial Proof in $K[t]$):** For any polynomial semi-invariant $f \in K[\operatorname{Rep}(Q, \alpha)]$ of weight $d\theta$ ($d \ge 1$), if $f(M) \neq 0$, then $M$ is $\theta$-semistable.

**Proof.**
1. Every $V \le K^q$ gives subrep $(V, \mathcal{L}_A \cdot V)$; every subrep $(V, W)$ satisfies $\mathcal{L}_A \cdot V \le W$.
2. Coordinatewise $\sqcup$ and $\sqcap$ preserve subrepresentations, and Grassmann's identity at each vertex $v \in Q_0$ makes $\theta \cdot \underline{\dim}$ exact modular; unique $N_{\min}, N_{\max}$ follow by min/max total dimension $\sum_v \dim N_v$.
3. Under $g \in GL(\alpha)$, $d^R_{g \cdot M} = \Phi_g^{\mathrm{cod}} \circ d^R_M \circ (\Phi_g^{\mathrm{dom}})^{-1}$ where $\det(\Phi_g^{\mathrm{dom}}) = \prod_v (\det g_v)^{\beta(v)}$ and $\det(\Phi_g^{\mathrm{cod}}) = \prod_a (\det g_{h(a)})^{\beta(t(a))} = \prod_v (\det g_v)^{\sum_{h(a)=v} \beta(t(a))}$; dividing gives $\prod_v (\det g_v)^{-\theta_\beta(v)}$.
   For certification: if $\det(d^R_M) \neq 0$, then $d^R_M$ is injective. For **any** subrep $N \le M$, $d^R_M$ restricts to $d^R_N : \bigoplus_v \operatorname{Hom}(R_v, N_v) \to \bigoplus_a \operatorname{Hom}(R_{t(a)}, N_{h(a)})$, which is therefore also injective! Hence $\dim(\text{dom } d^R_N) \le \dim(\text{cod } d^R_N)$, i.e., $\theta_\beta \cdot \underline{\dim}(N) = \langle \beta, \underline{\dim}(N) \rangle_Q \le 0$.
   On $K_m$, augmenting $[X_1^\top; \cdots; X_m^\top]$ to an invertible $md \times md$ block matrix $W$ whose first $(m-1)d$ columns invert $[R_1 \mid \cdots \mid R_m]$ triangularizes $d^R_M$ into $\begin{pmatrix} * & -I_n \otimes ([R] W_1) \\ \sum A_i \otimes X_i & 0 \end{pmatrix}$, giving $\det(d^R_M) = c(R) \det(\sum A_i \otimes X_i)$.
4. Suppose $N \le M$ has $k := d(\theta \cdot \underline{\dim}(N)) \ge 1$. In adapted bases $M_v = N_v \oplus N'_v$, each $M_a = \begin{pmatrix} M_a^{11} & M_a^{12} \\ 0 & M_a^{22} \end{pmatrix}$. Acting by $\lambda(t)_v = \operatorname{diag}(t I_{\dim N_v}, I_{\dim N'_v})$ gives $(\lambda(t) \cdot M)_a = \begin{pmatrix} M_a^{11} & t M_a^{12} \\ 0 & M_a^{22} \end{pmatrix}$ (pure polynomial in $t$, zero $t^{-1}$ poles!) and character weight $t^{-k}$. Thus $t^k \cdot f(\lambda(t) \cdot M) = f(M)$ in $K[t]$; setting $t = 0$ yields $f(M) = 0$. $\square$

*(Explicit $18 \times 18$ Schofield matrix $d^R_{L_{\mathrm{skew3}}}$ verified in Suite 5 with $\det(d^R_{L_{\mathrm{skew3}}}) = -1$, $c(R) = 1$, exact $GL_3 \times GL_3$ equivariance, and King 1-PS vanishing.)*

---

## Section 4: Exact Cross-Target Bridges (`CH(q)`, `SNC`, `Tuza`)

### Bridge 4.1 — `CH(q)`: Exact `D_r` Embedding, New `L5 = L4` Collapse Theorem, & Quiver Semi-Invariants Transcending `Sp_{2d}`

Let $(A, B)$ be reflexive compatible relations on $V$, $i \in V$, $J \subseteq V \setminus \{i\}$, $I = \{i\} \cup J$, $m \ge 1$, and $W_v \le K^I$ the zero-sum fiber submodules of `cloud_ch_closure/lean/NcRankPencil.lean`. Define the **base `CH(q)` matrix space** $\mathcal{L}_{\mathrm{CH}}(A, B, i, J, m)$:
- Domain $E = \bigoplus_{v \in V} \bigoplus_{s \in \operatorname{Fin} m} W_v$ (dimension $q_{\mathrm{tot}} = m \sum_v \dim W_v$), Codomain $F = \bigoplus_{z \in V} K^I$;
- Generators: for each $(v, z)$ with $B(v, z)$ and each $s \in \operatorname{Fin} m$, $A_{v, z, s} : E \to F$ injects the $(v, s)$-summand $W_v$ identically into the $z$-summand $K^I$.

#### Theorem 4.1 (Exact `L5 = L4` Collapse, Slot-Uniform Vertex-Decoupling, & Automatic Wong Extraction for `CH(q)`)

Over **every field $K$**:
1. **Exact `D_r` Embedding:** Every block-size-$r$ realization `D_r G` in `NcRankPencil.lean` is an exact $r$-blowup $B(A_{v,z,s}, G_{v,z,s})$ of $\mathcal{L}_{\mathrm{CH}}$. For every subspace tuple $U_v \le W_v$, setting $U_\oplus := \bigoplus_{v, s} U_v$ gives $\dim U_\oplus - \dim(\mathcal{L}_{\mathrm{CH}} \cdot U_\oplus) = \operatorname{subspaceScore}(B, m, U)$, so `NcRankPencil.finrank_ker_Dr_ge_of_subspaceTuple` is a 1-line corollary of Theorem 1.2!
2. **`L5 = L4` Completeness & Automatic Decoupling:** For **any** (possibly cross-vertex, cross-slot entangled!) subspace $V_{\mathrm{ent}} \le E$, define $U_v := \bigsqcup_{s \in \operatorname{Fin} m} \pi_{v, s}(V_{\mathrm{ent}}) \le W_v$ and $U_\oplus := \bigoplus_{v \in V} (U_v)^m$. Then:
   - $V_{\mathrm{ent}} \le U_\oplus$ (so $\dim V_{\mathrm{ent}} \le \dim U_\oplus$), AND
   - $\mathcal{L}_{\mathrm{CH}} \cdot V_{\mathrm{ent}} = \mathcal{L}_{\mathrm{CH}} \cdot U_\oplus = \bigoplus_{z \in V} S_z(U)$ (exact equality!).
   Consequently:
   $$q_{\mathrm{tot}} - \operatorname{ncRank}(\mathcal{L}_{\mathrm{CH}}) = \max_{U_v \le W_v} \operatorname{subspaceScore}(B, m, U),$$
   and **every** optimal shrunk subspace $V \in \mathcal{O}(\mathcal{L}_{\mathrm{CH}})$ satisfies **$V = U_\oplus$** (automatically slot-uniform and vertex-decoupled — no entangled "`L5`" subspace can strictly beat `L4`!).
3. **Deterministic Polynomial-Time Extraction:** By Theorem 2.2, running the Second Wong Sequence on a generic $A \in \mathcal{L}_{\mathrm{CH}}$ deterministically extracts the exact `L4`-optimal tuple $(U_v)$! *(Verified in Suite 6: on `C_4` with `B = A + (0,2)` vs `B = A`, and on the 7-vertex `L3 > L1` witness from `TheoremAPlusAndHierarchy.lean`, where Wong stabilizes in **2 steps**, yielding $\dim V_{\min} = 33$, $\dim W = 27$, $\operatorname{ncCorank} = 6 = \sum a_j$, and automatically discovering the exact slot-uniform pruned tuple $U_3 = \operatorname{span}\{e_6 - e_3\}$!)*
4. **Why Higher-Degree Quiver Semi-Invariants Strictly Transcend Static Bilinear `Sp_{2d}` Forms:**
   - Static bilinear alternating/symplectic forms (`DATG/Core/SymplecticChannels.lean`, degree $1$ per slot, $d = 1$) force even rank on every odd-dimensional fiber: on $L_{\mathrm{alt}(2k+1)}$ (in particular $q = 3$: $L_{\mathrm{skew3}}$), **every** $d = 1$ commutative semi-invariant $\det(\sum x_i A_i)$ vanishes identically!
   - By Theorem 1.4 and Theorem 3.4(3), the nonlinear degree-$2(2k+1)$ Schofield–Derksen–Weyman quiver semi-invariant $\det(d^R_M) = c(R) \det(\sum A_i \otimes X_i)$ at $d = 2$ (reducing on $L_{\mathrm{skew3}}$ to the degree-4 commutator determinant $\det([X_3, X_2])$) is **nonvanishing over every field $K$**, certifying $(1, -1)$-semistability and full `ncRank = 2k + 1`.

**Proof of (2).** Because each generator $A_{v,z,s}$ reads only the $(v, s)$-coordinate and writes into block $z$, $A_{v,z,s}(V_{\mathrm{ent}}) = \iota_z(\pi_{v,s}(V_{\mathrm{ent}}))$. Summing over $v : B(v, z)$ and $s \in \operatorname{Fin} m$ gives $(\mathcal{L}_{\mathrm{CH}} \cdot V_{\mathrm{ent}})_z = \bigsqcup_{v : B(v, z)} \bigsqcup_s \pi_{v, s}(V_{\mathrm{ent}}) = \bigsqcup_{v : B(v, z)} U_v = S_z(U) = (\mathcal{L}_{\mathrm{CH}} \cdot U_\oplus)_z$. Hence $f(U_\oplus) = f(V_{\mathrm{ent}}) - (\dim U_\oplus - \dim V_{\mathrm{ent}}) \le f(V_{\mathrm{ent}})$. If $V_{\mathrm{ent}} \in \mathcal{O}(\mathcal{L}_{\mathrm{CH}})$, minimality forces $\dim U_\oplus = \dim V_{\mathrm{ent}}$, hence $V_{\mathrm{ent}} = U_\oplus$. $\square$

---

### Bridge 4.2 — `SNC` ($q = 2$, Solved Sept 2026): Weighted Hall Transport as Bipartite Doubly-Stochastic Scaling

For any finite bipartite residual relation $R \subseteq V \times V$ with Edmonds matrix space $\mathcal{L}_R = \operatorname{span}\{ E_{u, v} \mid (u, v) \in R \}$:
1. **Zero Noncommutative Gap at $q = 2$:** By Theorem 1.5(5), $\operatorname{rk}_1(\mathcal{L}_R) = \operatorname{ncRank}(\mathcal{L}_R) = \nu(R)$, and tight subsets form a distributive DM lattice (explaining structurally why $q = 2$ reduces cleanly to bipartite Hall transport in `WeightedBCCT.lean` & `DATG/Targets/SNC.lean`, whereas $q \ge 3$ hits genuine `rk_1 < ncRank` noncommutativity).
2. **Weighted Hall Transport $\iff$ Doubly-Stochastic Scaling:** For any weight $w : V \to \mathbb{Q}_{>0}$ and nonnegative flow $c : R \to \mathbb{Q}_{\ge 0}$, setting $T(X) = \sum_{(u,v) \in R} c_{u,v} E_{u,v} X E_{u,v}^\top$ gives $T(I) = \operatorname{diag}(\sum_v c_{u,v})$ and $T^*(I) = \operatorname{diag}(\sum_u c_{u,v})$. Thus $T(I) = \operatorname{diag}(w) = T^*(I)$ is **identically** a $w$-conservative Hall transport flow, and Theorem 3.1's Trace-SOS identity specializes directly to the exact flow-cut identity
   $$w(N_R(S)) - w(S) = \sum_{u \in N_R(S),\, v \notin S} c_{u, v} \ge 0 \qquad \forall S \subseteq V.$$
   *(Verified in Suite 7.)*

---

### Bridge 4.3 — `Tuza` / 3-Uniform Hypergraph Packing: Lovász Skew-Symmetric & Alternating-3-Tensor `rk_1 < ncRank` Gaps

Let $G = (V, E)$ be a simple graph with triangle hypergraph $\mathcal{H}(G) = (E, \mathcal{T}(G))$ (more generally any 3-uniform hypergraph $\mathcal{H} = (U, \mathcal{E})$ with $|U| = N$, packing number $\nu(\mathcal{H})$, and transversal number $\tau(\mathcal{H})$).

#### Theorem 4.2 (Lovász LMP Triangle-Packing Space $\mathcal{L}_{\mathrm{pack}}(G)$)

For each triangle $T = \{a, b, c\} \in \mathcal{T}(G)$, define the rank-2 skew-symmetric generator $S_T := (e_a - e_c) \wedge (e_b - e_c) = (E_{ab} - E_{ba}) + (E_{bc} - E_{cb}) + (E_{ca} - E_{ac}) \in M_{|E|}(K)$, and $\mathcal{L}_{\mathrm{pack}}(G) := \operatorname{span}_K\{ S_T \mid T \in \mathcal{T}(G) \}$. Let $c(\Gamma_\triangle(G))$ be the number of connected components of the edge-triangle co-membership graph. Then over every field $K$:
1. **Packing Sandwich:** $2\nu(G) \le \operatorname{rk}_1(\mathcal{L}_{\mathrm{pack}}(G)) \le \operatorname{ncRank}(\mathcal{L}_{\mathrm{pack}}(G)) \le |E(G)| - c(\Gamma_\triangle(G))$.
2. **Exact Odd-Quotient `rk_1 < ncRank` Separation on Sharp Tuza Extremals (`K_4`, `K_5`):**
   - Whenever $|E| - c(\Gamma_\triangle)$ is odd, every $M \in \mathcal{L}_{\mathrm{pack}}(G)$ is alternating on an odd-dimensional quotient, forcing $\operatorname{rk}_1(\mathcal{L}_{\mathrm{pack}}(G)) \le |E| - c(\Gamma_\triangle) - 1$.
   - On **$K_4$** ($\nu = 1, \tau = 2$, $|E| = 6, c = 1$): the pure $\{0, 1\}$ $d = 2$ blowup $(I_2, E_{11}, E_{22}, S_2)$ achieves rank $10 = 2 \cdot 5$ over both $\mathbb{Q}$ and $\mathbb{F}_2$, proving
     $$\operatorname{rk}_1(\mathcal{L}_{\mathrm{pack}}(K_4)) = 4 < 5 = \operatorname{rk}_2(\mathcal{L}_{\mathrm{pack}}(K_4)) = \operatorname{ncRank}(\mathcal{L}_{\mathrm{pack}}(K_4)).$$
   - On **$K_5$** ($\nu = 2, \tau = 4$, $|E| = 10, c = 1$): $\operatorname{rk}_1 = 8 < 9 = \operatorname{rk}_2 = \operatorname{ncRank}$.
   - By contrast, on the planar 4-wheel $W_4$ ($|E| = 8$), the rim subspace $V = K^{E_{\mathrm{rim}}} + \operatorname{span}(\mathbf{1})$ ($\dim V = 5$, $\dim(\mathcal{L}_{\mathrm{pack}} \cdot V) = 3$) certifies $\operatorname{rk}_1 = \operatorname{ncRank} = 6$.

#### Theorem 4.3 (Alternating 3-Tensor Contraction Space $\mathcal{L}_\wedge(\mathcal{H})$ & Transversal Bound)

For any 3-uniform hypergraph $\mathcal{H} = (U, \mathcal{E})$ ($|U| = N$), define the contracted skew-symmetric slices $(A_k)_{ij} := \sum_{\{i,j,k\} \in \mathcal{E}} \operatorname{sgn}(i, j, k)$ ($k \in U$) and $\mathcal{L}_\wedge(\mathcal{H}) := \operatorname{span}_K\{ A_k \mid k \in U \} \le M_N(K)$ (note $\mathcal{L}_\wedge(K_3) = L_{\mathrm{skew3}}$!). Over **every field $K$**:
1. **Universal `rk_1` Ceiling:** Every $M(c) = \sum_{k \in U} c_k A_k$ is alternating AND satisfies **$M(c) \cdot c = 0$** identically (since $\Omega_{ijk}$ is alternating in $(j, k)$). Hence $\operatorname{rank}(M(c))$ is even and $\le N - 1$, proving
   $$\operatorname{rk}_1(\mathcal{L}_\wedge(\mathcal{H})) \le 2 \left\lfloor \frac{N - 1}{2} \right\rfloor = \begin{cases} N - 2 & \text{if } N \text{ is even,} \\ N - 1 & \text{if } N \text{ is odd.} \end{cases}$$
2. **Arbitrarily Large $3/2$ Gap & Unit-Determinant $K_4$ Separation:**
   - For $\nu$ disjoint triangles ($\mathcal{H} = \nu \cdot K_3$, $N = 3\nu$): $\operatorname{rk}_1 = 2\nu < 3\nu = \operatorname{rk}_2 = \operatorname{ncRank}$ (exact $3/2$ ratio!).
   - On $K_4$'s triangle-edge hypergraph ($N = 6, \nu = 1, \tau = 2$): the pure $\{0, 1\}$ $d = 2$ witness $(E_{12}, S_2, E_{21}, E_{11}, E_{11}, I_2)$ has **unit determinant $\det = +1 \in \mathbb{Z}$**, certifying over **every field $K$** of every characteristic:
     $$\operatorname{rk}_1(\mathcal{L}_\wedge(K_4)) = 4 < 6 = \operatorname{rk}_2(\mathcal{L}_\wedge(K_4)) = \operatorname{ncRank}(\mathcal{L}_\wedge(K_4)).$$
3. **Unconditional Transversal Shrunk-Subspace Bound:** For **any** transversal $C \subseteq U$ ($|C| = \tau(\mathcal{H})$), restricting to slices outside $C$, $\mathcal{L}_\wedge(\mathcal{H}; U \setminus C) := \operatorname{span}_K\{ A_k \mid k \in U \setminus C \}$, satisfies $\mathcal{L}_\wedge(\mathcal{H}; U \setminus C) \cdot K^{U \setminus C} \le K^C$ (since no hyperedge lies in $U \setminus C$). Hence $V = K^{U \setminus C}$ certifies unconditionally over **every field $K$**:
   $$\operatorname{ncRank}\!\big(\mathcal{L}_\wedge(\mathcal{H}; U \setminus C)\big) \le N - (N - |C|) + |C| = 2 |C| = 2 \tau(\mathcal{H}).$$

*(All theorems in Bridge 4.3 verified in exact arithmetic over $\mathbb{Q}$ and $\mathbb{F}_2$ in Suite 8.)*

---

## Section 5: Lean 4.35.0 Formalization Blueprint (`cloud_core_v7/lean/NoncommutativeRankAndQuivers.lean`)

### Pure-Mathlib Import List (Verified Present in Mathlib rev `56a00585...`)

```lean
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
```

### Namespace & Declaration Roadmap (Strictly `{propext, Classical.choice, Quot.sound}`)

```lean
namespace DATG.Core.NoncommutativeRankAndQuivers

/-! ### Section 1: Matrix Spaces, `ncRank`, Blowups, & Modular Shrunk-Subspace Lattice -/
def spaceImg (L : Submodule K (E →ₗ[K] F)) (V : Submodule K E) : Submodule K F :=
  ⨆ f ∈ L, V.map f

noncomputable def shrunkScore [FiniteDimensional K E] [FiniteDimensional K F]
    (L : Submodule K (E →ₗ[K] F)) (V : Submodule K E) : ℕ :=
  Module.finrank K E - Module.finrank K V + Module.finrank K (spaceImg L V)

noncomputable def ncRank [FiniteDimensional K E] [FiniteDimensional K F]
    (L : Submodule K (E →ₗ[K] F)) : ℕ :=
  sInf (Set.range (shrunkScore L))

def matSpan (A : ι → Matrix P Q K) : Submodule K ((Q → K) →ₗ[K] (P → K)) :=
  Submodule.span K (Set.range fun i => (A i).mulVecLin)

def blowupMat (A : ι → Matrix P Q K) (X : ι → Matrix D D K) : Matrix (P × D) (Q × D) K :=
  ∑ i : ι, Matrix.kronecker (A i) (X i)

-- Core Theorems of Section 1:
theorem ncRank_eq_min_zeroBlockScore ...            -- Theorem 1.1(1)
theorem ncRank_transpose ...                        -- Theorem 1.1(2)
theorem rank_blowup_le_mul_ncRank ...               -- Theorem 1.2(1) [6-line tensor lift]
theorem maxBlowupRank_superadd ...                  -- Theorem 1.2(2)
theorem rk1_le_rkd_le_ncRank ...                    -- Theorem 1.2(3)
theorem ncRank_blowup_mul ...                       -- Theorem 1.3
theorem skew3_det_block_commutator ...              -- Theorem 1.4(1) [exact over CommRing R]
theorem skew3_exact_separation ...                  -- Theorem 1.4(1) [rk_1=2 < 3=rk_2=ncRank ∀ K]
theorem altOdd_all_separation ...                   -- Theorem 1.4(2) [∀ k ≥ 1, ∀ K]
theorem shrunkScore_submodular ...                  -- Theorem 1.5(1)
theorem optimalShrunk_closed_sup_inf ...            -- Theorem 1.5(2) + exact L·(V₁⊓V₂) = L·V₁⊓L·V₂
theorem optimalShrunk_exists_unique_min_max ...     -- Theorem 1.5(3) [valid over infinite K!]
theorem span_id2_optimalShrunk_not_distributive ... -- Theorem 1.5(4) [M_3 diamond]
theorem bipartite_ncRank_eq_koenig ...              -- Theorem 1.5(5) [5-line RREF pivot proof]

/-! ### Section 2: First & Second Wong Sequences & Constructive Blowup Augmentation -/
def secondWong (L : Submodule K (E →ₗ[K] F)) (A : E →ₗ[K] F) : ℕ → Submodule K F
  | 0 => ⊥
  | k + 1 => spaceImg L ((secondWong L A k).comap A)

def firstWong (L : Submodule K (E →ₗ[K] F)) (A : E →ₗ[K] F) : ℕ → Submodule K E
  | 0 => ⊤
  | k + 1 => ⨅ B ∈ L, ((firstWong L A k).map A).comap B

-- Core Theorems of Section 2:
theorem secondWong_mono_and_stabilizes ...          -- Theorem 2.1(1) [stabilizes at ≤ p]
theorem firstWong_anti_and_stabilizes ...           -- Theorem 2.1(2) [stabilizes at ≤ q]
theorem firstWong_orth_eq_secondWong_transpose ...  -- Theorem 2.1(3) [(U_k)⊥ = W_k(Aᵀ, Lᵀ)]
theorem wong_exact_ncRank_dichotomy ...             -- Theorem 2.2 [4-way iff + V_min & V_max]
theorem wong_tree_blowup_witness ...                -- Theorem 2.3(1) [inductive block-UT tree]
theorem wong_constructive_blowup_augmentation ...   -- Theorem 2.3(2) [rank(M) ≥ d·rank(A) + 1 ∀ K]
theorem wong_depth1_commutative_augment ...         -- Theorem 2.3(3) [|K| > rank A]
theorem blowup_sup_attained_eq_ncRank ...           -- Theorem 2.3(4)

/-! ### Section 3: Gurvits Operator Scaling, Capacity, & Quiver Semi-Invariants -/
-- Linearly ordered field K (NO square roots! Rational Gram-Schmidt projections):
theorem exists_orthProj_orderedField ...            -- Gram-Schmidt without √ over LinearOrderedField
theorem gurvits_doubly_stochastic_exact_sos ...     -- Theorem 3.1(1) [dim W - dim V = ∑ ‖P_W A_i (I-P_V)‖_F²]
theorem gurvits_doubly_stochastic_ncRank_eq ...     -- Theorem 3.1(2) [ncRank = n]
theorem gurvits_tight_orthogonal_splitting ...      -- Theorem 3.1(3) [V tight ↔ V⊥ tight]
theorem gurvits_quantitative_scaling_bound ...      -- Theorem 3.2(1-2)
theorem gurvits_epsilon_stopping ...                -- Theorem 3.2(3) [ε < 1/(2n-1) → ncRank = n]
-- Real operator capacity (over ℝ):
theorem gurvits_capacity_vanishes_of_shrunk ...     -- Theorem 3.3(1)
theorem gurvits_capacity_doubly_stochastic_eq_one ..-- Theorem 3.3(2) [6-line spectral-Jensen]
theorem gurvits_capacity_blowup_lower_bound ...     -- Theorem 3.3(4)
-- Directed Quivers & Schofield / King Semi-Invariants (over arbitrary field K):
structure FinQuiver where ...                       -- (Q0, Q1, tail, head)
structure QuiverRep (Q : FinQuiver) (K : Type*) ... -- (dimVec α, maps M_a)
def IsThetaSemistable ...                           -- ∀ N ≤ M, θ · dim N ≤ 0
theorem kronecker_semistable_iff_ncRank ...         -- Theorem 3.4(1)
theorem quiver_destab_modular_lattice ...           -- Theorem 3.4(2) [unique N_min, N_max]
def schofieldMap (R M : QuiverRep Q K) ...          -- d^R_M
theorem schofield_det_semiInvariant ...             -- Theorem 3.4(3a)
theorem schofield_det_ne_zero_implies_semistable ...-- Theorem 3.4(3b) [4-line restriction proof]
theorem king_poly_semiInvariant_implies_semistable .-- Theorem 3.4(4) [6-line K[t] 1-PS proof]

/-! ### Section 4: Cross-Target Bridges (`CH(q)`, `SNC`, `Tuza`) -/
theorem ch_L5_collapse_to_L4 ...                    -- Bridge 4.1 [slot-uniform vertex decoupling!]
theorem ch_subspaceScore_eq_ncCorank ...            -- Bridge 4.1 [exact completeness for D_r]
theorem snc_weighted_hall_of_doubly_stochastic ...  -- Bridge 4.2 [exact flow-cut SOS]
theorem tuza_L_pack_sandwich ...                    -- Bridge 4.3 [2ν ≤ rk_1 ≤ ncRank ≤ |E|-c]
theorem tuza_K4_L_pack_separation ...               -- Bridge 4.3 [4 < 5, unit/char-free {0,1} witness]
theorem tuza_L_wedge_rk1_ceiling ...                -- Bridge 4.3 [M(c)·c = 0 ⇒ rk_1 ≤ 2⌊(N-1)/2⌋]
theorem tuza_L_wedge_transversal_bound ...          -- Bridge 4.3 [ncRank(U \ C) ≤ 2 τ(H)]
theorem tuza_K4_L_wedge_unit_det_separation ...     -- Bridge 4.3 [det = +1 ⇒ 4 < 6 ∀ K!]

end DATG.Core.NoncommutativeRankAndQuivers
```

### Lean 4.35.0 Formalization Engineering Notes (Avoiding Known Pitfalls)

1. **Zero `TensorProduct` boilerplate:** Model $K^Q \otimes K^D$ concretely as `(Q × D) → K` with `Matrix.kronecker`, so `rank_blowup_le_mul_ncRank` and `ncRank_blowup_mul` use only `LinearEquiv.curry` (`(Q × D → K) ≃ₗ[K] (D → Q → K)`) and `Module.finrank_pi` — zero universe issues, instant compilation.
2. **Zero `Nat` subtraction hazards:** Whenever writing `q - dim V + dim W`, maintain `hV : finrank K V ≤ finrank K E` (`Submodule.finrank_le V`) and prove submodularity in `ℕ` using `omega` after casting Grassmann's identities.
3. **Characteristic-free `L_skew3` & `L_alt(2k+1)`:** Use `Matrix.det_mul` + `Matrix.det_fromBlocks_zero₂₁` for the exact block-commutator identity over ANY `CommRing R`; specialize to `R = K` for `Field K` so `char K = 2` is handled automatically with zero case split!
4. **Rational Gram–Schmidt without square roots:** For `Theorem 3.1` & `3.2`, prove `exists_orthProj_orderedField` by induction on `finrank K V` over `[Field K] [LinearOrder K] [IsStrictOrderedRing K]`: splitting off a nonzero vector $v \in V$ gives $V = K v \oplus (V \cap \{v\}^\perp)$ because $\langle v, v \rangle > 0$, directly yielding $P_V = \langle v, v \rangle^{-1} v v^\top + P_{V \cap \{v\}^\perp}$ in ~30 lines of Lean with zero real-analysis imports!
5. **Wong-Tree Induction:** In `wong_tree_blowup_witness`, package the existential as a lightweight structure `WongBlowupWitness A w` holding `(d : ℕ)`, `(hd : 0 < d)`, `(M : Matrix (Fin d × P) (Fin d × Q) K)` (or `Fin d → Fin d → Matrix P Q K` block-indexed!), `(x : Fin d → Q → K)` with `x 0 = 0`, `M` strictly upper-triangular with diagonal `A` and off-diagonal blocks in `L`, and `M *ᵥ x = single 0 w`. Indexing blocks directly by `Fin d` (concatenating `Fin 1 ⊕ (Σ j, Fin (d_j))` via `Fintype.equivFin`) makes the induction completely elementary and ~60 lines!
6. **Clean verification command:**
   ```bash
   lake env lean -Dweak.linter.mathlibStandardSet=true -Dweak.linter.style.whitespace=true -DautoImplicit=false cloud_core_v7/lean/NoncommutativeRankAndQuivers.lean
   ```
   Every public theorem gets an explicit `#guard_msgs in #print axioms` block confirming axioms strictly inside `{propext, Classical.choice, Quot.sound}`.
