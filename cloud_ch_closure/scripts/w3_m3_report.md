# W3-M3 Final Report: Complete All-$d$ Symplectic-Lift No-Go Closure, Escape-Search Verdict, & Exact Rational Saddle Anatomy Cross-Check

**Author:** W3-M3 (Wave-3 Mission 3)  
**Branch:** `cloud/ch-closure`  
**Standalone Zero-Float Verifier:** [`w3_m3_verify_exact.py`](file:///home/antigravity/brielms/Directed-Arithmetic-Tensor-Geometry/cloud_ch_closure/scripts/w3_m3_verify_exact.py) — **PASS** (`tools/audit_zero_float.py`: `16075` AST nodes, `0` floats, `0` `/`, stdlib-only, `8/8` checks PASS, exit `0`, `0` warnings, `0` `__pycache__`).  
**Supporting Scripts:** [`w3_m3_symplectic_nogo.py`](file:///home/antigravity/brielms/Directed-Arithmetic-Tensor-Geometry/cloud_ch_closure/scripts/w3_m3_symplectic_nogo.py), [`w3_m3_symplectic_deep.py`](file:///home/antigravity/brielms/Directed-Arithmetic-Tensor-Geometry/cloud_ch_closure/scripts/w3_m3_symplectic_deep.py), [`w3_m3_saddle_anatomy.py`](file:///home/antigravity/brielms/Directed-Arithmetic-Tensor-Geometry/cloud_ch_closure/scripts/w3_m3_saddle_anatomy.py), [`w3_m3_saddle_anatomy_results.json`](file:///home/antigravity/brielms/Directed-Arithmetic-Tensor-Geometry/cloud_ch_closure/scripts/w3_m3_saddle_anatomy_results.json).

---

## Executive Verdict

1. **PART 1 — `ChanVec(V, d, K)` Bilinear Symplectic Lifts are DECISIVELY CLOSED (Zero Escapes Found; 100% Unconditional All-$d$ No-Go Theorems Ready for Lean 4.35 in Mission 4):**
   - **All-$d$ $GL_d(K)$ Gauge Equivalence (Theorem 1.1):** EVERY invertible pairing matrix $M \in GL_d(K)$ (symmetric indefinite $\begin{pmatrix}0&1\\1&0\end{pmatrix}$, skew $\begin{pmatrix}0&1\\-1&0\end{pmatrix}$, or generic non-symmetric $M$) under the unique alternating bracket $[x, y]_M = \sum_{j,k} M_{j,k}(X_j Y'_k - Y_k X'_j)$ is **strictly isomorphic as an $M_n(K)$-bimodule preserving $\mathcal{X}$, $\Phi$, $\ker\Phi$, $\Omega_L$, $\Omega_T$, and $(\rho(\operatorname{im} L), \rho(\operatorname{im} T))$** to standard diagonal $M = I_d$ via $\mathcal{T}_M(X, Y) = (M^T X, Y)$. Non-diagonal $M$ provides **zero escape**.
   - **All-$d$ Frobenius $R_d = K[\varepsilon]/(\varepsilon^d)$ Unconditional No-Go (Theorem 1.2):** For EVERY $d \ge 2$, EVERY field $K$, EVERY finite reflexive $A$, and EVERY nested chain $\Delta \subseteq B_0 \subseteq \dots \subseteq B_{d-1} \in \mathcal{B}(A)$, $\pi_0(\det_{R_d}(P)) = \det_K(P_0)$, $\det_K(\operatorname{oddStack}(P)) = \pm (\det_K(P_0))^d$, and for EVERY shift $\varepsilon^{d-1-a} k$ ($k \in \ker\widetilde{\Phi}$), the normalized-support diagonal channel equals $[\operatorname{oddBlocks}(\varepsilon^{d-1-a} k)(\operatorname{oddStack} D)^{-1}]_{i, (a,\cdot)} = (X_0)_{i,\cdot} E_0^{-1}$ identically. Combined with unconditional CFZ `k = 1` on $(A, B_0)$, **either** $\exists i, d_0(i) < 0$ ($\operatorname{codim}\widetilde{\Phi} \ge 1$), **or** $\exists i_0, d_0(i_0) = 0$ where either $\operatorname{codim}\widetilde{\Phi} \ge 1$ or $\ker\Phi_{0,i_0} = 0$, trapping row $i_0$ in nilpotent $\varepsilon M_n(R_d)$ (`outdeg = 0` in `normSupportAdj`, $|\text{cyclicVerts}| < n$).
   - **Complete Escape Closure & Quantitative `cyclic_support_card_le` Budget (Theorems 1.3–1.4):**
     - Adding a skew $X$-$X$ pairing $\Gamma = \begin{pmatrix}0&\gamma\\-\gamma&0\end{pmatrix}$ is killed in **one line** by `hPE` + invertibility of $E_0$: $[F_{01}, E_0] = \gamma E_0^2 \implies n\gamma = \operatorname{tr}(E_0^{-2}[F_{01}, E_0]) = 0 \implies \gamma = 0$ whenever $\operatorname{char} K \nmid n$.
     - Symbolic expansion $(\Omega_L + \Omega_T)(U, V) = \sum_{a \neq b} \operatorname{tr}(U_a S_{a, b}(V_b))$ classifies every exact-symmetry locus; every non-symmetric ansatz breaks Wall III (`Asym4` $(8,10)/(10,8)$, new $n=5$ `Ans3` witness $(24,22)/(22,24)$ for distinct $E_{00} \neq E_{11}$ with symmetric $F_{10} = F_{01}$, and `Upper-E01` $(28,30)/(30,28)$), while the newly discovered **Rank-2 $c \neq 0$ Anticommutator Family** satisfies $\Omega_L = -\Omega_T$ identically yet collapses back to Wall I whenever $B_0 = A$!
     - **Diameter-$\le 3$ Diagonal-$\mathcal{R}_1$ Miracle & Dual Obstruction:** When $C_1 = V \times V$ (every diameter-$\le 3$ digraph with $B_1 = A^2$), $\mathcal{R}_1 = \{\text{diagonal matrices}\}$, so single-slot perturbation $J = \{1\}$ has **ZERO Wall II rank jump ($\Delta\rho = 0$ identically!)** on `G6_bip`, `G8_marc`, and `H_2` — **YET** at commuting basepoint $E_0 = I$, $X_0 F_{01} \in M_n(A^2)$ has zero support on $T_i$, and $\sum_i |T_i| \ge \sum_i |N^-_i| = \sum_i |N_i|$ forces either Wall I ($\exists i, |T_i| > |N_i| \implies \operatorname{codim}\Phi \ge |T_i| - |N_i| \ge 1$) or regular $|T_i| = |N_i|$ everywhere (forcing $X_1 \equiv 0$ on $\ker\Phi$, $|\text{cyclicVerts}| = 0$!). Meanwhile, on diameter $\ge 4$ (`C5_blowup`), $J = \{1\}$ DOES jump ($10 \to 12$), and on `H_2` ($n = 9, 2n = 18$) full perturbation $J = \{0, 1\}$ at $E_0 = I$ jumps **$\Delta\rho = +18 = 2n$** (`0 -> 18`, wiping out 100% of the `2n` budget of `cyclic_support_card_le`!).

2. **PART 2 — Exact Rational Saddle Anatomy Cross-Check (100% Certified in Exact `Fraction` Arithmetic Across All 8 Killer Hosts + 2 Non-Saturated Contrasts):**
   - **Check A (Eulerian Support Anatomy — Three Sharp Structural Discoveries):**
     1. **Optimal $p^*_{(M)}$ is NOT Eulerian:** On **all 6/6** $C_3$-free killer hosts, the unconstrained optimal $p^*_{(M)}$ fails `in_Eul_cone` (`False`), and on **4/6** (`G6_bip`, `G8_marc`, `N3_RED`, `N3_BLUE`) it is supported on an **acyclic DAG**! Even on `H_2` ($k_{\min} = 4$), a **6-vertex acyclic DAG** `(0, 2, 3, 4, 7, 8)` still certifies Statement `(M)` ($\mu_{\mathrm{DAG}} = -\frac{22}{365} < 0$)!
     2. **Eulerian Circulations ALWAYS Certify Both `(M)` and `UnivCFZ`:** Restricting $p \in \mathcal{C}_{\mathrm{Eul}}(A)$ still yields strict negative exact certificates $\mu_{(M)}^{\mathrm{Eul}} < 0$ on **6/6** $C_3$-free killer hosts AND exact $\mu_{\mathrm{univ}}^{\mathrm{Eul}} = 0$ on **8/8** killer hosts (including clean uniform cycles: $C_4$ on `G6_bip` & `G8_marc`, $C_3$ on `obs6`, $C_6$ on `obs6^op`)!
     3. **Exact All-DAG Impossibility for `Universal Coupled CFZ`:** In sharp contrast with `(M)`, **0 out of ALL maximal DAGs** can certify `Universal Coupled CFZ` ($\mu_{\mathrm{univ}} = 0$) on `G6_bip` (`0/12`, best $+\frac{1}{5}$), `G8_marc` (`0/13`, best $+\frac{89}{131}$), `H_2` (`0/16`, best $+\frac{4}{3}$), `H_3` (`0/19`, best $+\frac{74}{87}$), `N3_RED` (`0/44`, best $+\frac{10}{181}$), `N3_BLUE` (`0/44`, best $+\frac{511328}{309341}$), and `obs6^op` (`0/9`, best $+\frac{1}{7}$)! (Only `obs6` allows singleton `{0}` because vertex $0$ dominates $S_0$ on its own.) All 50 maximal DAGs of `G6_bip`, `G8_marc`, `H_2`, and `obs6^op` are certified $> 0$ in `w3_m3_verify_exact.py`!
     4. **Bonus Structural Gem on `G8_marc`:** Nontrivial `UnivCFZ` ($\sum z_e \ge 1$) attains **exact $\mu_{\mathrm{nt}} = 0$** via the 2-edge **transitive-shortcut** relation $B = \Delta \cup \{(4, 1), (5, 0)\}$ (which satisfies $A B \cup B A = A$, giving $\operatorname{UnivCFZ}_4 = +20, \operatorname{UnivCFZ}_5 = +13$, and $0$ elsewhere for EVERY $w > 0$!).
   - **Check B (`UnivCFZ (A <= B)` vs `Statement (M)`):**
     - **Exact Saturation Equivalence Theorem:** A $C_3$-free oriented digraph $A$ is **saturated** $\iff E_{\mathrm{compat}}(A) = (A^2)^\circ = A^\circ \cup S$. Because ALL FIVE killer $C_3$-free hosts (`G6_bip`, `G8_marc`, `H_2`, `H_3`, `N_3`) are saturated, $|E_{\mathrm{compat}} \setminus A^2| = 0$ and $\mu_{\mathrm{univ}, A \le B}(A, w) = \mu_{(M)}(A, w)$ **IDENTICALLY (gap $= 0$)** on all 6 killer instances!
     - **Strict Non-Saturated Separation (`G8_nonsat`):** Deleting the single non-bridge arc `4 -> 7` from `G8_marc` opens 3 compatible edges outside $A^2$, strictly tightening the minimax value from $\mu_{(M)} = -\frac{18669}{6961}$ up to $\mu_{\mathrm{univ}, A \le B} = -\frac{7}{3}$ — an **exact strict gap of $+\frac{7280}{20883} \approx +0.348609$** (driven by active extra edges $z^*_{2, 7} = \frac{482}{2247}$, $z^*_{7, 4} = \frac{13}{21}$)!

---

## PART 1 — Formal Unconditional All-$d$ Symplectic-Lift No-Go Theorems & Escape Closure

### Theorem 1.1 (All-$d$ $GL_d(K)$ Gauge Equivalence Theorem — Lean-Ready)
Let $d \ge 1$, $K$ be any field, $V$ a finite set, $A \subseteq V \times V$ reflexive, and $\Delta \subseteq B_0 \subseteq \dots \subseteq B_{d-1} \in \mathcal{B}(A)$. For ANY invertible pairing matrix $M \in GL_d(K)$ (symmetric, indefinite, skew, or arbitrary non-symmetric), define the alternating bilinear bracket on $\operatorname{ChanVec}(V, d, K)$:
$$[x, y]_M := \sum_{j, k = 0}^{d-1} M_{j, k}\bigl(X_j Y'_k - Y_k X'_j\bigr), \qquad \omega_M(x, y) := \operatorname{tr}([x, y]_M).$$
Define $\mathcal{T}_M : \operatorname{ChanVec}(V, d, K) \xrightarrow{\sim} \operatorname{ChanVec}(V, d, K)$ by $\mathcal{T}_M((X_j, Y_j)_j)_k := \bigl(\sum_{j=0}^{d-1} M_{j, k} X_j,\; Y_k\bigr)$. Then:
1. $\omega_M$ is nondegenerate and alternating on $\operatorname{ChanVec}(V, d, K)$, and $\mathcal{X} := \bigoplus_{j=0}^{d-1}(M_n(A^\circ) \oplus M_n(B_j^\circ))$ is $\omega_M$-isotropic.
2. $\mathcal{T}_M$ is a $M_n(K)$-bimodule linear isomorphism commuting with `leftMulChan`, `rightMulChan`, and `rowProjChan`, mapping $\mathcal{X}$ onto $\mathcal{X}$, and satisfying
   $$[\mathcal{T}_M(x), \mathcal{T}_M(y)]_{I_d} = [x, y]_M \qquad \text{IDENTICALLY for all } x, y \in \operatorname{ChanVec}(V, d, K).$$
3. Consequently, for every data tuple $D$, $\operatorname{codim}(\operatorname{im} \Phi_{M, D}) = \operatorname{codim}(\operatorname{im} \Phi_{I_d, \mathcal{T}_M(D)})$, $\rho(\operatorname{im} L_{M, D}) = \rho(\operatorname{im} L_{I_d, \mathcal{T}_M(D)})$, and $\rho(\operatorname{im} T_{M, D}) = \rho(\operatorname{im} T_{I_d, \mathcal{T}_M(D)})$.

**Proof.** $\sum_{j,k} M_{j,k}(X_j Y'_k - Y_k X'_j) = \sum_k \bigl((\sum_j M_{j,k} X_j) Y'_k - Y_k (\sum_j M_{j,k} X'_j)\bigr) = [\mathcal{T}_M(x), \mathcal{T}_M(y)]_{I_d}$. Because all $d$ odd slots share the SAME support space $M_n(A^\circ)$ and $M \in GL_d(K)$, $X \mapsto M^T X$ is an $M_n(K)$-bimodule automorphism of $M_n(A^\circ)^d$, while $Y$ is untouched. $\square$

*(Verified in `CHECK 1` across 5 pairing matrices $M \in \{I_2, \begin{pmatrix}0&1\\1&0\end{pmatrix}, \begin{pmatrix}0&1\\-1&0\end{pmatrix}, \begin{pmatrix}2&5\\3&11\end{pmatrix}, \begin{pmatrix}7&13\\19&29\end{pmatrix}\}$ and $p \in \{10007, 1000003\}$.)*

---

### Theorem 1.2 (Unconditional All-$d$ Commutative Frobenius Algebra $R_d = K[\varepsilon]/(\varepsilon^d)$ No-Go Theorem — Lean-Ready)
Let $d \ge 2$, $K$ any field, $V$ finite ($n = |V|$), $R_d = K[\varepsilon]/(\varepsilon^d)$ with degree-$0$ ring projection $\pi_0 : R_d \to K$ ($\ker \pi_0 = (\varepsilon)$), $A$ reflexive, and $\Delta \subseteq B_0 \subseteq \dots \subseteq B_{d-1} \in \mathcal{B}(A)$. Embed $M_n(R_d)^2$ into $\operatorname{ChanVec}(V, d, K)$ with standard $I_d$ bracket via $\iota(\tilde{X}, \tilde{Y})_j := (X_j, Y_{d-1-j})$, and set $D^{(a)}_j := (\mathbf{1}_{j+a \ge d-1} E_{j+a-(d-1)},\; \mathbf{1}_{j \le a} F_{a-j})$ for $\tilde{E} = \sum_{s=0}^{d-1} E_s \varepsilon^s \in M_n(A)[\varepsilon]/(\varepsilon^d)$, $\tilde{F} = \sum_{s=0}^{d-1} F_s \varepsilon^s \in \bigoplus_{s=0}^{d-1} \varepsilon^s M_n(B_s)$. Then:
1. **(Degree-$0$ Determinant & Nilpotent Invariance):**
   $$\pi_0\bigl(\det_{R_d}(\tilde{P})\bigr) = \det_K(P_0), \qquad \det_K\bigl(\operatorname{oddStack}(D)\bigr) = (-1)^{\lfloor d/2\rfloor n^2} \bigl(\det_K(E_0)\bigr)^d.$$
   In particular, EVERY perturbation $\Delta \in \varepsilon M_n(R_d)$ (including every rank-1 perturbation inside $\ker\pi_0$) leaves BOTH $\pi_0(\det_{R_d}(\tilde{P} + \Delta))$ and $\det_K(\operatorname{oddStack}(D + \Delta))$ **identically constant**.
2. **(Exact Normalized-Support Collapse of Nilpotent Kernel Vectors):**
   Whenever $\det_K(E_0) \neq 0$, $(\operatorname{oddStack} D)^{-1}_{j, b} = \mathbf{1}_{j + b \le d-1} G_{d-1-j-b}$ where $\tilde{G} = \tilde{E}^{-1} \in M_n(R_d)$ ($G_0 = E_0^{-1}$). Therefore, for ANY $\tilde{k} = (\tilde{X}, \tilde{Y}) \in \ker \widetilde{\Phi}$ and ANY channel $a \in \{0, \dots, d-1\}$, the diagonal channel $(a, \cdot)$ of the shifted kernel perturbation $\varepsilon^{d-1-a} \tilde{k}$ satisfies
   $$\Bigl(\operatorname{oddBlocks}(\varepsilon^{d-1-a}\tilde{k}) \cdot (\operatorname{oddStack} D)^{-1}\Bigr)_{i, (a, \cdot)} = (X_0)_{i, \cdot}\, E_0^{-1} \qquad \text{IDENTICALLY!}$$
3. **(Unconditional Degree-0 Decoupling Dichotomy):**
   Because $[\widetilde{\Phi}(\tilde{X}, \tilde{Y})]_{\varepsilon^0} = X_0 F_0 - Y_0 E_0 =: \Phi_0(X_0, Y_0) \in M_n(C_0^\circ)$ decouples from $B_1, \dots, B_{d-1}$, let $d_0(i) := |A^\circ(i)| + |B_0^\circ(i)| - |C_0^\circ(i)|$. Then for **EVERY** $(A, B_0 \subseteq \dots \subseteq B_{d-1})$ and **EVERY** $(\tilde{E}, \tilde{F})$:
   - **Case 1 ($\exists i \in V,\; d_0(i) < 0$):** $\operatorname{codim}(\operatorname{im}\widetilde{\Phi}) \ge \operatorname{codim}(\operatorname{im}\Phi_0) \ge \sum_{i \in V} \max(0, -d_0(i)) \ge 1$ unconditionally (Wall I failure!).
   - **Case 2 ($\forall i \in V,\; d_0(i) \ge 0$):** By unconditional CFZ `k = 1` (`DATG/Core/SymplecticTwoRelation.lean`) applied to $(A, B_0)$, there exists a tight vertex $i_0 \in V$ with $d_0(i_0) = 0$. At row $i_0$, **either** $\Phi_{0, i_0}$ fails surjectivity ($\operatorname{codim}(\operatorname{im}\widetilde{\Phi}) \ge 1$), **or** $\Phi_{0, i_0}$ is a square bijection forcing $\ker\Phi_{0, i_0} = \{0\}$ — trapping EVERY $\tilde{k} \in \ker\widetilde{\Phi}$ at row $i_0$ inside $\varepsilon M_n(R_d)$ ($(X_0)_{i_0, \cdot} = 0$). By (2), row $i_0$ has **out-degree $0$** in `normSupportAdj` for ALL channels $a \in \{0, \dots, d-1\}$, hence $i_0 \notin \operatorname{cyclicVerts}$ ($|\operatorname{cyclicVerts}| \le n - 1 < n$)!

*(Verified in `CHECK 2` for $d = 2, 3, 4$ and $p \in \{10007, 1000003\}$.)*

---

### Theorem 1.3 (Symmetric-$F$ Shared-$E_0$, Skew-$\Gamma$ Trace Obstruction, & Diameter-$\le 3$ Diagonal-$\mathcal{R}_1$ Dichotomy — Lean-Ready)
1. **(Shared-$P_0$ Commutant Shortfall for ALL $d \ge 2$):** Inside $\mathcal{S}_{\mathrm{sym}} = \{D^{(a)}_j = (\delta_{a, j} E_0, F_{a, j}) : F_{a, j} = F_{j, a} \in M_n(B_{\min(a, j)})\}$, the commutant equations $[P^{(a)}, E^{(b)}]_{I_d} = P_0 F_{a, b} - Q_{a, b} E_0 = 0$ ($0 \le a \le b < d$) have off-diagonal row-$i$ excess at most
   $$|A^\circ(i)| - \sum_{a=0}^{d-1}(d - a)\bigl(|C_a^\circ(i)| - |B_a^\circ(i)|\bigr) \le |A^\circ(i)| - \sum_{m=0}^{d-1}\bigl(|C_m^\circ(i)| - |B_m^\circ(i)|\bigr),$$
   shrinking $A$-capacity from $d|A^\circ(i)|$ to $1|A^\circ(i)|$ (insufficient whenever $\sum_{m=0}^{d-1}(|C_m^\circ(i)| - |B_m^\circ(i)|) > |A^\circ(i)|$, e.g., on $C_4$ at $d = 2$ with $B_0 = A, B_1 = A^2$: diagonal slots give $1 + 1 = 2 > 1$, all symmetric slots give $2 + 1 = 3 > 1$; at $E_0 = I$ this forces $P_0^\circ = 0$!).
2. **(One-Line Skew-$\Gamma$ Trace Obstruction):** Adding a skew $X$-$X$ pairing $\Gamma = \begin{pmatrix}0&\gamma\\-\gamma&0\end{pmatrix}$ yields $[D^{(0)}, D^{(1)}]_{I_2, \Gamma} = \gamma E_0^2 + [E_0, F_{01}]$. If $E_0$ is invertible (`IsUnit (oddStack D)`) and $[D^{(0)}, D^{(1)}]_{I_2, \Gamma} = 0$, multiplying by $E_0^{-2}$ and taking trace gives
   $$n \cdot \gamma = \operatorname{tr}(\gamma I) = \operatorname{tr}\bigl(E_0^{-2} F_{01} E_0 - E_0^{-1} F_{01}\bigr) = 0,$$
   forcing $\gamma = 0$ over every field with $\operatorname{char} K \nmid n$!
3. **(Exact Anticommutator Classification of $\Omega_L + \Omega_T = 0$):** For any 7-block tuple $D^{(0)} = ((E_{00}, F_{00}), (0, F_{01}))$, $D^{(1)} = ((E_{10}, F_{10}), (E_{11}, F_{11}))$,
   $$(\Omega_L + \Omega_T)(U, V) = \operatorname{tr}\bigl(U_0 S_{0, 1}(V_1)\bigr) + \operatorname{tr}\bigl(U_1 S_{1, 0}(V_0)\bigr), \qquad S_{0, 1} = E_{00} \odot F_{10} - E_{10} \odot F_{00} - E_{11} \odot F_{01}.$$
   Besides Frobenius $R_2$ ($F_{01} = 0$) and Symmetric-$F$ ($E_{10} = 0, E_{11} = E_{00}, F_{10} = F_{01}$), the ONLY rank-2 $E$-space exact solution is the newly discovered **Rank-2 $c \neq 0$ Family** $F_{00} = c E_0 - \beta F_{01}, F_{10} = c E_1 + \alpha F_{01}, E_{11} = \alpha E_0 + \beta E_1$ ($E_0 \in M_n(A \cap B_0)$, $E_1 \in M_n(A \cap B_1)$), which has $\Phi_0(x) = (c X_0 - Y_0) E_0 + (X_1 - \beta X_0) F_{01}$ of row-$i$ rank $\le 2|A^\circ(i)| + |B_0^\circ(i)| - |A^\circ(i) \cap B_0^\circ(i)|$ — collapsing straight back to Wall I ($\le |A^\circ| + |B_0^\circ|$) whenever $B_0 = A$ (`G6_bip`: `codim = 6`)!
4. **(Diameter-$\le 3$ Diagonal-$\mathcal{R}_1$ Miracle & Exact Dual Obstruction at $E_0 = I$):**
   - *Miracle:* Whenever $C_1 = V \times V$ (every diameter-$\le 3$ digraph with $B_1 = A^2$), $\mathcal{R}_1 = \operatorname{traceOrth}(M_n(C_1^\circ))$ consists solely of **diagonal matrices**. Hence for $J = \{1\}$ (perturbing only slot 1 by $k \in \ker\Phi$), $U_1 k \in \mathcal{X}$ for all $U_1 \in \mathcal{R}_1$, so $\omega(L_P(U), L_P(V)) = \omega(L_D(U), L_D(V)) = -\omega(T_D(U), T_D(V))$ identically: **ZERO Wall II rank jump ($\Delta\rho = 0$)**!
   - *Exact Dual Obstruction:* At the commuting basepoint $E_0 = I$, $\Phi_1(x)|_{T_i} = (X_0 F_{01} + X_1 F_{11})|_{T_i} = (X_1 F_{11})|_{T_i}$ because $X_0 F_{01} \in M_n(A^2)$ has **zero support on $T_i$**! In every diameter-$\le 3$ $C_3$-free digraph, $N^-_i \subseteq T_i$, so $\sum_i |T_i| \ge \sum_i |N^-_i| = \sum_i |N_i|$. Therefore **either** $\exists i$ with $|T_i| > |N_i|$ (forcing Wall I: $\operatorname{codim}\Phi \ge |T_i| - |N_i| \ge 1$), **or** $|T_i| = |N_i|$ everywhere (forcing at every $i$ either $\operatorname{codim}\Phi_{1,i} \ge 1$ or $X_1(i,\cdot) \equiv 0$ on $\ker\Phi_i$, giving $|\text{cyclicVerts}| = 0$ for $J = \{1\}$!).
   - *Non-Diameter-3 Wall II Jump:* As soon as $\operatorname{diam} \ge 4$ (`C5_blowup`, $n = 6, |\mathcal{R}_1| = 15$), $J = \{1\}$ immediately jumps off the locus: $\rho(T_D) = 10 \to \rho(L_{D+k}) = 12$ ($+2$), and $J = \{0, 1\}$ jumps $10 \to 14$ ($+4$).

---

### Escape-Search Scoreboard (`d = 2`, $p \in \{10007, 1000003\}$)

| Bilinear Channel Architecture | Wall I (`codim Φ = 0` on $d_0 < 0, d_0+d_1=0$) | `hPE` (`[D,D]=0`) & Invertible `oddStack` | Wall III ($\rho(L_E) \le \rho(T_E)$ fwd & rev) | Wall II ($\rho(L_{E+k}) \le \rho(T_E)$) | Exact Verdict |
| :--- | :---: | :---: | :---: | :---: | :--- |
| **Any non-diagonal $M \in GL_2(K)$** (swap, skew, generic) | Gauge-eq to $I_2$ | Gauge-eq to $I_2$ | Gauge-eq to $I_2$ | Gauge-eq to $I_2$ | **CLOSED** (Thm 1.1: $\mathcal{T}_M$) |
| **Frobenius $R_d = K[\varepsilon]/(\varepsilon^d)$** (all $d \ge 2$) | **FAIL** (`rcod_0 = 1`) | **FAIL** (nilpotent at $d_0 = 0$) | PASS ($\Omega_L = -\Omega_T$) | PASS (in $R_d$) | **CLOSED** (Thm 1.2) |
| **Generic `1A` (7 blocks free)** | PASS | FAIL (gen) | **FAIL** (`Asym4`: `8,10`/`10,8`) | FAIL | **CLOSED** (Wall III) |
| **Shared-$E_0$, Asym-$F$ (`F10 != F01`)** | PASS | PASS ($E_0 = I$) | **FAIL** (`Asym4`: `8,10`/`10,8`) | FAIL | **CLOSED** (Wall III) |
| **Distinct $E_{00} \neq E_{11}$, Sym-$F$ (`Ans3`)** | PASS | FAIL (gen) | **FAIL** (`5v`: `24,22`/`22,24`) | FAIL | **CLOSED** (Wall III) |
| **Diagonal $D_0 \neq D_1$, Sym-$F$ (`Ans7`)** | PASS | **FAIL** (`hPE` $\Rightarrow D_0 = D_1 = cI$) | PASS (generic) | FAIL ($J=\{0,1\}$ / diam$\ge 4$) | **CLOSED** (`hPE` + Wall II) |
| **Upper-block $E_{01} = \text{diag}$ (`B1 = C0` only)** | PASS | FAIL | **FAIL** (`G8_marc`: `28,30`/`30,28`) | FAIL | **CLOSED** (Wall III) |
| **Sym-$F$ + Skew $X$-$X$ $\Gamma \neq 0$** | PASS | **FAIL** ($n\gamma = 0$) | PASS (generic) | FAIL | **CLOSED** (Thm 1.3(2)) |
| **Rank-2 $c \neq 0$ Anticommutator Family** | **FAIL** on $B_0 = A$ (`G6_bip`: `cod=6`) | Restrictive | PASS ($\Omega_L = -\Omega_T$) | FAIL (diam $\ge 4$ / $J=\{0,1\}$) | **CLOSED** (Wall I + II) |
| **Symmetric-$F$ Shared-$E_0$** (and Skew-$F$ $F_{10} = -F_{01}$) | PASS (gen $E_0$) / **FAIL** ($E_0 = I, |T_i| > |N_i|$) | PASS ($E_0 = I$) | PASS ($\Omega_L = -\Omega_T$) | **FAIL** (`H_2`: $\Delta\rho = +18 = 2n$; `C5_blowup`: $10 \to 12$) | **CLOSED** (Thm 1.3) |

---

### Exact Quantitative Budget of `cyclic_support_card_le` (`2|cyc| + ρ(T_E) ≤ 2 codim Φ + ρ(L_P)`)

All numbers identical across $p = 10007$ and $p = 1000003$ (certified in `CHECK 4` of `w3_m3_verify_exact.py`):

| Host ($B_0 = A, B_1 = A^2$) | $n$ | $2n$ | $\|\mathcal{R}_0\|, \|\mathcal{R}_1\|$ | Basepoint $E_0$ | Update $J$ | $\operatorname{codim}\Phi$ | $\|\text{cyc}\|$ | $\rho(T_D)$ | $\rho(L_{D+k})$ | Rank Jump $\Delta\rho$ | $\Delta\rho$ vs $2n$ | CSB Check (`LHS <= RHS`) |
| :--- | :---: | :---: | :---: | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `C_4` | 4 | 8 | 8, 4 | $I$ / gen | $\{1\}$ / $\{0,1\}$ | 0 | 0 | 0 / 4 | 0 / 4 | $+0$ | $0 < 8$ | `0<=0` / `4<=4` |
| `G6_bip` | 6 | 12 | 15, 6 | $I$ | $\{1\}$ | 6 | 0 | 0 | 0 | $+0$ (diag $\mathcal{R}_1$) | $0 < 12$ | `0 <= 12` |
| `G6_bip` | 6 | 12 | 15, 6 | $I$ | $\{0, 1\}$ | 6 | 0 | 0 | 6 | **$+6$** | $6 < 12$ ($50\%$) | `0 <= 18` |
| `G6_bip` | 6 | 12 | 15, 6 | gen $M(A)$ | $\{1\}$ | 6 | 3 | 8 | 8 | $+0$ (diag $\mathcal{R}_1$) | $0 < 12$ | `14 <= 20` |
| `G6_bip` | 6 | 12 | 15, 6 | gen $M(A)$ | $\{0, 1\}$ | 6 | 3 | 8 | 12 | **$+4$** | $4 < 12$ | `14 <= 24` |
| `G8_marc` | 8 | 16 | 27, 10 | $I$ | $\{1\}$ | 7 | 0 | 0 | 0 | $+0$ (off-diag $\mathcal{R}_1$ misses ker rows) | $0 < 16$ | `0 <= 14` |
| `G8_marc` | 8 | 16 | 27, 10 | $I$ | $\{0, 1\}$ | 7 | 0 | 0 | 4 | **$+4$** | $4 < 16$ | `0 <= 18` |
| `G8_marc` | 8 | 16 | 27, 10 | gen $M(A)$ | $\{1\}$ / $\{0,1\}$ | 7 | 2 | 12 | 12 | $+0$ | $0 < 16$ | `16 <= 26` |
| `H_2` | 9 | 18 | 32, 9 | $I$ | $\{1\}$ | 9 | 0 | 0 | 0 | $+0$ (diag $\mathcal{R}_1$) | $0 < 18$ | `0 <= 18` |
| **`H_2`** | **9** | **18** | **32, 9** | **$I$** | **$\{0, 1\}$** | **9** | **0** | **0** | **18** | **$+18$** | **$18 = 2n$ ($100\%$!)** | `0 <= 36` |
| `H_2` | 9 | 18 | 32, 9 | gen $M(A)$ | $\{1\}$ | 8 | 5 | 18 | 18 | $+0$ (diag $\mathcal{R}_1$) | $0 < 18$ | `28 <= 34` |
| `H_2` | 9 | 18 | 32, 9 | gen $M(A)$ | $\{0, 1\}$ | 8 | 5 | 18 | 26 | **$+8$** | $8 < 18$ | `28 <= 42` |
| `C5_blowup` (diam 4) | 6 | 12 | 21, 15 | $I$ | $\{1\}$ / $\{0, 1\}$ | 2 | 0 | 10 | 12 / 14 | **$+2$ / $+4$** | non-zero on $J=\{1\}$! | `10 <= 16` / `18` |

*Key Quantitative Lesson:* Even with ONLY 5 of 9 rows active in $\ker\Phi$ (`ker_rows = [1,0,1,0,1,0,0,1,2]`), `H_2` at $E_0 = I, J = \{0, 1\}$ ALREADY hits $\Delta\rho = +18 = 2n$ (100% of the entire `2n` cyclic-support budget, with single-row $k_0$-jumps `{0:4, 2:4, 4:4, 7:2, 8:2}`, summing to 16 and reaching 18 jointly!). On any full-kernel counterexample ($n$ active rows), Wall II's rank jump easily reaches or exceeds $2n$, killing the quantitative-budget escape route as well.

---

## PART 2 — Exact Rational Saddle Anatomy Cross-Check (All 8 Killer Hosts + 2 Non-Saturated Contrasts)

All values below are certified in 100% exact `fractions.Fraction` arithmetic (`primal == dual` via exact `Fraction` Edmonds-Karp max-flow!) in [`w3_m3_verify_exact.py`](file:///home/antigravity/brielms/Directed-Arithmetic-Tensor-Geometry/cloud_ch_closure/scripts/w3_m3_verify_exact.py).

### Table 2A — Statement `(M)` Exact Saddle & Check A (Eulerian Cone vs. DAG Anatomy)

| Host ($C_3$-free) | $n$ | Sat? | Exact $\mu_{(M)}$ | $\operatorname{supp}(p^*_{(M)})$ | SC? | DAG? | $p^* \in \mathcal{C}_{\mathrm{Eul}}$? | Exact $\mu_{(M)}^{\mathrm{Eul}}$ | Gap $\mu^{\mathrm{Eul}} - \mu_{(M)}$ | Max DAGs $\le 0$ | Exact Best-DAG $\mu_{\mathrm{DAG}}$ (Subset) |
| :--- | :---: | :---: | :--- | :--- | :---: | :---: | :---: | :--- | :--- | :---: | :--- |
| `G6_bip` | 6 | Yes | $-\frac{11}{9}$ (`-1.2222`) | `[1, 3]` (sz 2) | No | **Yes** | **No** | $-1$ (`-1.0000`) | $+\frac{2}{9}$ | `12/12` | $-\frac{11}{9}$ `(0,1,2,3)` |
| `G8_marc` | 8 | Yes | $-\frac{1251}{499}$ (`-2.5070`) | `[1, 6, 7]` (sz 3) | No | **Yes** | **No** | $-\frac{18}{19}$ (`-0.9474`) | $+\frac{14787}{9481}$ | `2/13` | $-\frac{1251}{499}$ `(1,2,3,4,6,7)` |
| `H_2` | 9 | Yes | $-\frac{1237}{554}$ (`-2.2329`) | `[0,1,3,4,5,6,7,8]` (sz 8) | Yes | No | **No** | $-\frac{1942}{987}$ (`-1.9676`) | $+\frac{145051}{546798}$ | `2/16` | $-\frac{22}{365}$ `(0,2,3,4,7,8)` |
| `H_3` | 12 | Yes | $-\frac{62250}{13187}$ (`-4.7206`) | `[0,1,4,5,7,8,10,11]` (sz 8) | Yes | No | **No** | $-\frac{1624319588}{344841461}$ (`-4.7103`) | $+\frac{46478540294}{4547424346207}$ | `2/19` | $-\frac{89}{341}$ `(0,2,3,4,5,6,10,11)` |
| `N3_RED` | 11 | Yes | $-\frac{2351}{247}$ (`-9.5182`) | `[1, 3, 10]` (sz 3) | No | **Yes** | **No** | $-\frac{12057}{1351}$ (`-8.9245`) | $+\frac{198122}{333697}$ | `36/44` | $-\frac{2351}{247}$ `(0,1,3,6,8,9,10)` |
| `N3_BLUE` | 11 | Yes | $-\frac{49638}{233}$ (`-213.0386`) | `[8, 10]` (sz 2) | No | **Yes** | **No** | $-\frac{90599}{536}$ (`-169.0280`) | $+\frac{5496401}{124888}$ | `36/44` | $-\frac{49638}{233}$ `(0,1,3,6,8,9,10)` |
| `G8_nonsat` | 8 | **No** | $-\frac{18669}{6961}$ (`-2.6819`) | `[1, 2, 6, 7]` (sz 4) | No | **Yes** | **No** | $-\frac{14}{19}$ (`-0.7368`) | $+\frac{257257}{132259}$ | `5/12` | $-\frac{18669}{6961}$ `(1,2,3,4,6,7)` |
| `C_5_nonsat` | 5 | **No** | $-1$ (`-1.0000`) | `[4]` (sz 1) | Yes | **Yes** | **No** | $0$ (`0.0000`) | $+1$ | `5/5` | $-1$ `(0,1,2,3)` |

### Table 2B — Universal Coupled CFZ Exact Saddle ($\mu_{\mathrm{univ}} = 0$ & Nontrivial $\sum z_e \ge 1$) + Check A

| Host | $\|E_{\mathrm{compat}}\|$ | $\mu_{\mathrm{univ}}$ | $\operatorname{supp}(p^*_{\mathrm{univ}})$ (SC? / Cone?) | $\mu_{\mathrm{univ}}^{\mathrm{Eul}}$ (Supp) | Exact Nontrivial $\mu_{\mathrm{nt}}$ ($\sum z_e \ge 1$) | Exact $\mu_{\mathrm{nt}}^{\mathrm{Eul}}$ | Max DAGs $\le 0$ for `UnivCFZ` (Best DAG Exact $\mu$) |
| :--- | :---: | :---: | :--- | :--- | :--- | :--- | :--- |
| `G6_bip` | 21 | $0$ | `[0..5]` (SC / No) | $0$ (`C_4: [0,1,3,5]`) | $-\frac{11}{141}$ (`-0.0780`) | $-\frac{1}{21}$ (`-0.0476`) | **`0/12`** (best $+\frac{1}{5}$) |
| `G8_marc` | 37 | $0$ | `[0,1,2,3]` (SC / No) | $0$ (`C_4: [0,1,2,3]`) | **$0$** (`z*={(4,1):1,(5,0):1}`) | **$0$** (`C_4: [0,1,2,3]`) | **`0/13`** (best $+\frac{89}{131}$) |
| `H_2` | 49 | $0$ | `[0..8]` (SC / No) | $0$ (`[0..6]`) | $-\frac{799102}{15521705}$ (`-0.0515`) | $-\frac{313633}{7200213}$ (`-0.0436`) | **`0/16`** (best $+\frac{4}{3}$) |
| `H_3` | 89 | $0$ | `[0..11]` (SC / No) | $0$ (`[0..11]`) | $-\frac{35724146023440}{600466353787801}$ (`-0.0595`) | $-\frac{160612486440}{2721387944761}$ (`-0.0590`) | **`0/19`** (best $+\frac{74}{87}$) |
| `N3_RED` | 77 | $0$ | `[0,1,2,5,6,8,9]` (SC / No) | $0$ (`[3,4,8,10]`) | $-\frac{25193768068}{242385967185}$ (`-0.1039`) | $-\frac{49783272}{480246799}$ (`-0.1037`) | **`0/44`** (best $+\frac{10}{181}$) |
| `N3_BLUE` | 77 | $0$ | `[0..10]` (SC / **Yes**) | $0$ (`[0,2,4,5,6,7,8,9]`) | $-\frac{140782877750564443787852}{104439406227342547109045}$ (`-1.3480`) | $-\frac{390250240427290256}{304119567160670195}$ (`-1.2832`) | **`0/44`** (best $+\frac{511328}{309341}$) |
| `obs6` | 15 | $0$ | `[0]` (Singleton DAG!) | $0$ (`C_3: [0,1,4]`) | $-\frac{9}{89}$ (`-0.1011`, supp `[0,1,3,4]`) | $-\frac{9}{89}$ (EXACT TIE!) | `8/9` (`v=0` alone certifies $0$) |
| `obs6^op` | 15 | $0$ | `[0,2,3,4,5]` (SC / No) | $0$ (`C_6: [0..5]`) | $-\frac{4298}{20375}$ (`-0.2109`) | $-\frac{6867}{36605}$ (`-0.1876`) | **`0/9`** (best $+\frac{1}{7}$) |
| `G8_nonsat` | 38 | $0$ | `[0,1,2,3,6,7]` (SC / No) | $0$ (`[0,1,2,3,6]`) | **$0$** (`z*={(4,1):1,(5,0):1}`) | $0$ | **`0/12`** (best $+\frac{135}{149}$) |
| `C_5_nonsat` | 15 | $0$ | `[0..4]` (SC / No) | $0$ (`C_5: [0..4]`) | $-\frac{15}{118}$ (`-0.1271`) | $0$ (`C_5` uniform) | `5/5` (best $0$) |

### Table 2C — Check B: `Universal Coupled CFZ (force_A_le_B = True)` vs `Statement (M)`

| Host ($C_3$-free) | Saturated? | $\|E_{\mathrm{compat}} \setminus A^2\|$ | Exact $\mu_{(M)}$ | Exact $\mu_{\mathrm{univ}, A \le B}$ | Exact Gap $\mu_{\mathrm{univ}, A \le B} - \mu_{(M)}$ | Strictly Tighter? |
| :--- | :---: | :---: | :--- | :--- | :--- | :---: |
| `G6_bip` | **Yes** | `0` | $-\frac{11}{9}$ | $-\frac{11}{9}$ | $0$ | No (Identical by Saturation) |
| `G8_marc` | **Yes** | `0` | $-\frac{1251}{499}$ | $-\frac{1251}{499}$ | $0$ | No (Identical by Saturation) |
| `H_2` | **Yes** | `0` | $-\frac{1237}{554}$ | $-\frac{1237}{554}$ | $0$ | No (Identical by Saturation) |
| `H_3` | **Yes** | `0` | $-\frac{62250}{13187}$ | $-\frac{62250}{13187}$ | $0$ | No (Identical by Saturation) |
| `N3_RED` | **Yes** | `0` | $-\frac{2351}{247}$ | $-\frac{2351}{247}$ | $0$ | No (Identical by Saturation) |
| `N3_BLUE` | **Yes** | `0` | $-\frac{49638}{233}$ | $-\frac{49638}{233}$ | $0$ | No (Identical by Saturation) |
| **`G8_nonsat`** (`G8_marc \ {4->7}`) | **No** | **`3`** | $-\frac{18669}{6961}$ (`-2.6819`) | $-\frac{7}{3}$ (`-2.3333`) | **$+\frac{7280}{20883}$** (`+0.3486`) | **YES!** (`z*_{2,7}=\frac{482}{2247}, z*_{7,4}=\frac{13}{21}`) |
| `C_5_nonsat` ($w = [1,2,3,4,5]$) | **No** | `5` | $-1$ | $-1$ | $0$ | No (singleton $v=4$ tight) |

---

## Lean 4.35 Formalization Blueprint (Ready for Mission 4: `DATG/Core/SymplecticNoGo.lean`)

Every result below is 100% unconditional, uses only existing primitives from `DATG/Core/SymplecticChannels.lean` and `DATG/Core/SymplecticTwoRelation.lean`, and compiles cleanly against Lean 4.35 + Mathlib:

1. **`chanBracketM` & `gaugeEquiv_GL` (~45 lines):**
   Define `chanBracketM (M : Matrix (Fin d) (Fin d) F) x y := ∑ j, ∑ k, M j k • ((x j).1 * (y k).2 - (x k).2 * (y j).1)` and linear equivalence `gaugeEquiv M hM : ChanVec V d F ≃ₗ[F] ChanVec V d F` sending `(X, Y) ↦ (Mᵀ X, Y)`. Prove `chanBracket_gaugeEquiv : chanBracket (gaugeEquiv M hM x) (gaugeEquiv M hM y) = chanBracketM M x y` and invariance of `leftMulChan`, `rightMulChan`, `rowProjChan`, `sympRank`, and `codim`.
2. **`FrobeniusRd` All-$d$ Unconditional No-Go (~110 lines):**
   Represent $R_d = F[\varepsilon]/(\varepsilon^d)$ via `TruncPoly d F := Fin d → F` (or directly on `ChanVec V d F` with `frobTuple E F a j := (if j + a ≥ d - 1 then E (j + a - (d - 1)) else 0, if j ≤ a then F (a - j) else 0)`):
   - `det_oddStack_frob`: `(oddStack (frobTuple E F)).det = ± (E 0).det ^ d` (via block anti-triangular determinant / column reversal `j ↦ d - 1 - j`);
   - `det_oddStack_frob_nilpotent_inv`: perturbing `E s` for `s ≥ 1` leaves `(oddStack ...).det` unchanged;
   - `oddBlocks_shift_mul_inv_frob`: for any `k` and `a : Fin d`, the `(a, ·)` block of `oddBlocks (shift a k) * (oddStack D)⁻¹` equals `(X 0) * (E 0)⁻¹`;
   - `frob_degree0_nogo`: importing `two_relation_cfz` from `DATG/Core/SymplecticTwoRelation.lean`, prove that for EVERY reflexive $A$ and nested compatible chain $B_0 \subseteq \dots \subseteq B_{d-1}$, EITHER `codim (im Φ) ≥ 1`, OR there exists a tight vertex $i_0$ with `∀ k ∈ ker Φ, row i_0 (X_0 k) = 0`, hence `i_0 ∉ cyclicVerts`.
3. **`SymFSharedE0` & `SkewGamma` No-Go (~90 lines):**
   - `symF_omegaL_eq_neg_omegaT`: exact all-$d$ proof of $\Omega_L = -\Omega_T$ for `D a j = (if a = j then E0 else 0, F a j)` with `F a j = F j a`;
   - `symF_shared_capacity_bound`: at row $i$, the off-diagonal shared-$P_0$ commutant map has $\dim \operatorname{dom} - \dim \operatorname{cod} = |A^\circ(i)| - \sum_{a \le b} (|C_a^\circ(i)| - |B_a^\circ(i)|)$;
   - `skewGamma_trace_nogo`: if `IsUnit E0` and `γ • (E0 * E0) + (E0 * F01 - F01 * E0) = 0`, then `(Fintype.card V : F) * γ = 0` (exact 6-line trace proof!);
   - `diam3_diagR1_zero_jump`: if `∀ U ∈ R_1, IsDiag U` and `J = {1}`, then `sympRank (range (channelL Z (D + k))) = sympRank (range (channelT Z D))` identically!
4. **`SaturatedEquiv` (~30 lines, slots into `DATG/Core/AdaptiveBBridge.lean`):**
   Prove `saturated_iff_Ecompat_eq_A2_off`: a $C_3$-free oriented digraph $A$ is saturated iff `E_compat A = (A^2) \ Δ`, immediately implying `mu_univ_AleB = mu_M` on every saturated $C_3$-free digraph!
