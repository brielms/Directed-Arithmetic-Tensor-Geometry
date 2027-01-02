# W2-A-BLUE Proof Notes: Symplectic Lifting Quadrilemma for Universal Coupled CFZ, Exact Cycle/Circulation Duality Identities, and Unconditional Weighted `SNC_3` Theorems

**Author:** W2-A-BLUE (Wave-2 Mission A — Blue Team)  
**Branch:** `cloud/ch-closure`  
**Exact Verification Suite:** [`w2_a_blue_verify_exact.py`](file:///home/antigravity/brielms/Directed-Arithmetic-Tensor-Geometry/cloud_ch_closure/scripts/w2_a_blue_verify_exact.py) — **PASS** (`tools/audit_zero_float.py`: `12833` AST nodes, `0` floats, `0` `/`, stdlib-only, exit `0`, `0` warnings, `0` `__pycache__`).

---

## Executive Summary & Alignment with Live Wave-2 Sync

In light of W2-A-RED's exact rational refutations of `(M_arc, 1/2)`, full asymmetric `(M_arc)`, `(M_2vertex)`, `(M_2path)`, and `(M_3vertex)` (`H_2`, $n = 9$, where $k_{\min} = 4$ is achieved only on a directed 4-cycle `[0, 1, 3, 5]`), while BOTH **Universal Coupled CFZ** (arbitrary reflexive $A$, nested chains $\Delta \subseteq B_0 \subseteq \dots \subseteq B_{d-1} \in \mathcal{B}(A)$) and **Directed 4-Cycle Dual Support `(M_C4)` / Full `(M)`** survive 100% of attacks, our proved theorems cleanly split into three pillars directly advancing those two surviving proof targets:

1. **Engine 1 — The All-$d$ Symplectic Lift Quadrilemma for Universal Coupled CFZ (Theorems E1.1–E1.3):**
   We completely classify all bilinear lifts of CFZ `k = 1` (`DATG/Core/SymplecticTwoRelation.lean` & `DATG/Core/SymplecticChannels.lean`) to $d$-step nested chains $B_0 \subseteq \dots \subseteq B_{d-1} \in \mathcal{B}(A)$. We prove **two exact all-$d$ left-right symplectic symmetry theorems over every field $K$** — (a) the Commutative Frobenius Algebra Lift $R_d = K[\varepsilon]/(\varepsilon^d)$ and (b) the **All-$d$ Symmetric-$F$ Shared-$E_0$ Diagonal-Channel Lift** $D^{(a)}_j = (\delta_{a, j} E_0, F_{a, j})$ with $F_{a, j} = F_{j, a} \in M(B_{\min(a, j)})$ — plus the **Prefix Surjectivity Lemma**, and pinpoint the **exact four-way algebraic wall** obstructing `cyclic_support_card_le` (including an explicit minimal $n = 4$ `(8, 10)` vs `(10, 8)` rank asymmetry witness for `1A` and an exact `G6_bip` perturbation rank-jump witness `0 -> 6` / `8 -> 12` for Wall II).
2. **Engine 2 — Exact Acyclic Local-Sink Explanation, Directed $k$-Cycle Telescoping Identity, & Eulerian Circulation Duality Bound (Theorems E2.1–E2.3):**
   Generalizing our exact 2-vertex $\alpha = 1/2$ arc-cancellation identity to arbitrary directed cycles and circulations yields an **exact telescoping identity for every directed $k$-cycle $C$** and an **Eulerian Circulation Bound** certifying Statement `(M)` whenever any directed cycle satisfies $\sum_{i \in C} w(N_{v_i}) \le \sum_{i \in C} w(S_{v_{i+1}} \cap T_{v_i})$. This immediately explains structurally why all acyclic supports ($|K| \le 3$ in $C_3$-free digraphs) suffer a local-sink / local-source decoupling defect, whereas directed 4-cycles (automatically chordless in $C_3$-free digraphs!) telescope all Type-2 coupling around the cycle, certifying `G6_bip` (`-4`), `N3_RED` (`-26`), `N3_BLUE` (`-550`), `K55_d3` (`-6`), and `C7(1, 2)` (`0`) in one line! We also record our independent exact rational refutations of fixed $\alpha = 1/2$ alone (`C_7(1, 2)`, $w = [1, 10, 1, 1, 8, 2, 4]$) and crude arc bound `C0` (`K_{5,5}(d_H = 3)`, $w = [5,5,5,5,5,2,2,2,2,2]$).
3. **Engine 3 — Unconditional Weighted Harmonic Arc Theorem, Real-Weighted `SNC_3` on Diameter-$\le 3$ Complete Oriented Bipartite Digraphs, & Bipartite No-Split Theorems (Theorems E3.1–E3.3):**
   A completely elementary, zero-symplectic **10-line unconditional proof of full real-weighted `SNC_3`** on every diameter-$\le 3$ complete oriented bipartite digraph $K_{H, L}$ (ready for immediate <60-line Lean 4.35 formalization!), plus the 3-line Weighted Harmonic Arc Theorem, the Prime-Cyclic $\mathbb{Z}_p$ Cauchy-Davenport No-Split Theorem, and the compatible bipartite CFZ `k = 1` lift on $H \sqcup L$.

---

## ENGINE 1 — Symplectic Lifting of CFZ `k = 1` to Nested Chains $B_0 \subseteq \dots \subseteq B_{d-1} \in \mathcal{B}(A)$

Let $V$ be a finite set ($n = |V|$), $K$ an arbitrary field, $A \subseteq V \times V$ a reflexive relation, and $\Delta \subseteq B_0 \subseteq B_1 \subseteq \dots \subseteq B_{d-1} \subseteq V \times V$ a nested chain of compatible relations ($A \cap B_{d-1}^T = \Delta$). Set $C_m := A B_m \cup B_m A$, and denote off-diagonal parts by $R^\circ := R \setminus \Delta$. The $d$-chain Universal Coupled CFZ target inequality asks for $i \in V$ such that
$$d\,|A^\circ(i)| + \sum_{m=0}^{d-1} |B_m^\circ(i)| \le \sum_{m=0}^{d-1} |C_m^\circ(i)|.$$
Assume for contradiction that for **every** $i \in V$,
$$d\,|A^\circ(i)| + \sum_{m=0}^{d-1} |B_m^\circ(i)| > \sum_{m=0}^{d-1} |C_m^\circ(i)|. \tag{$\star_d$}$$

Recall the multichannel symplectic framework in [`DATG/Core/SymplecticChannels.lean`](file:///home/antigravity/brielms/Directed-Arithmetic-Tensor-Geometry/DATG/Core/SymplecticChannels.lean): on $\operatorname{ChanVec}(V, d, K) := (M_n(K) \times M_n(K))^d$ with bracket $[x, y] := \sum_{j=0}^{d-1} (x_{j, 1} y_{j, 2} - x_{j, 2} y_{j, 1})$ and traced alternating form $\omega(x, y) := \operatorname{tr}([x, y])$, Theorem `cyclic_support_card_le` proves that for an isotropic row-projection-closed $\mathcal{X}$ with zero odd diagonals, target spaces $\mathcal{Z}_a = M_n(C_a^\circ)$, and commuting basepoint $(P_0, E)$ ($[P_0^{(a)}, E^{(b)}] = 0$) with invertible `oddStack P_0` and `diagVertexBlock P_0 i`, there exists an allowed perturbation $P = P_0 + k$ ($k_a \in K = \ker \Phi$ for $a \in J$) with invertible `oddStack P` such that
$$2\,|\text{cyclicVerts}| + \rho(\operatorname{im} T_E) \le 2\,\operatorname{codim}(\operatorname{im} \Phi) + \rho(\operatorname{im} L_P). \tag{CSB}$$
To derive a contradiction from $(\star_d)$ via `(CSB)`, a bilinear lift must simultaneously achieve:
- **(A) Prefix/Full Surjectivity:** $\operatorname{codim}(\operatorname{im} \Phi) = 0$;
- **(B) Invertible Commuting Basepoint & Non-Nilpotent Perturbation:** $[P_0^{(a)}, E^{(b)}] = 0$, invertible odd blocks, and $K = \ker \Phi$ generates a nontrivial cyclic perturbation at every row;
- **(C) Pullback Symplectic Rank Dominance:** $\rho(\operatorname{im} L_P) \le \rho(\operatorname{im} T_E)$ for the perturbed tuple $P = P_0 + k$.

---

### Lemma E1.0 (Unconditional All-$d$ Prefix Surjectivity / Hall Dominance)
**Statement.** Under $(\star_d)$, for EVERY nonempty subset $I \subseteq \{0, 1, \dots, d-1\}$ and EVERY $i \in V$,
$$d\,|A^\circ(i)| + \sum_{m \in I} |B_m^\circ(i)| > \sum_{m \in I} |C_m^\circ(i)|.$$

**Proof.** Because $A$ is reflexive ($\Delta \subseteq A$), we have $B_m = \Delta B_m \subseteq A B_m \subseteq C_m$, hence $B_m^\circ(i) \subseteq C_m^\circ(i)$ and $|C_m^\circ(i)| - |B_m^\circ(i)| \ge 0$ for every $m \in \{0, \dots, d-1\}$. Therefore, dropping indices $m \notin I$ from the right-hand side of $(\star_d)$ only decreases it:
$$\sum_{m \in I} \bigl(|C_m^\circ(i)| - |B_m^\circ(i)|\bigr) \le \sum_{m=0}^{d-1} \bigl(|C_m^\circ(i)| - |B_m^\circ(i)|\bigr) < d\,|A^\circ(i)|. \qquad \square$$

*Consequence:* If all $d$ odd-channel copies $X_0, \dots, X_{d-1} \in M(A^\circ)$ feed generically into every slot $\mathcal{Z}_m = M(C_m^\circ)$, then the dimension Hall condition holds on EVERY subset of slots $I$!

---

### Theorem E1.1 (All-$d$ Commutative Frobenius Algebra Lift $R_d = K[\varepsilon]/(\varepsilon^d)$ & Double Obstruction)
Let $R_d := K[\varepsilon]/(\varepsilon^d)$ with graded Frobenius trace $\operatorname{tr}_{\varepsilon^{d-1}}\bigl(\sum_{m=0}^{d-1} M_m \varepsilon^m\bigr) := \operatorname{tr}(M_{d-1})$. On $M_n(R_d) \times M_n(R_d)$, define the alternating form
$$\widetilde{\omega}\bigl((\widetilde{X}, \widetilde{Y}), (\widetilde{X}', \widetilde{Y}')\bigr) := \operatorname{tr}_{\varepsilon^{d-1}}\bigl(\widetilde{X}\widetilde{Y}' - \widetilde{Y}\widetilde{X}'\bigr).$$
(Equivalently, on $\operatorname{ChanVec}(V, d, K)$ with anti-diagonal coupling $M_{\mathrm{anti}}[j][k] = \mathbf{1}_{j+k = d-1}$.)

**Statement.** For EVERY field $K$, EVERY finite reflexive $A$, and EVERY nested chain $\Delta \subseteq B_0 \subseteq \dots \subseteq B_{d-1} \in \mathcal{B}(A)$:
1. $\widetilde{\omega}$ is nondegenerate and alternating on $M_n(R_d)^2$ ($\dim_K = 2d n^2$).
2. $\widetilde{\mathcal{X}} := \bigoplus_{m=0}^{d-1} \varepsilon^m (M_n(A^\circ) \oplus M_n(B_m^\circ))$ is **isotropic** under $\widetilde{\omega}$.
3. For $\widetilde{\mathcal{Z}} := \bigoplus_{m=0}^{d-1} \varepsilon^m M_n(C_m^\circ)$, its $\operatorname{tr}_{\varepsilon^{d-1}}$-orthogonal complement is $\widetilde{\mathcal{R}} = \bigoplus_{a=0}^{d-1} \varepsilon^{d-1-a} \mathcal{R}_a$, where $\mathcal{R}_a = \operatorname{traceOrth}(M_n(C_a^\circ))$.
4. For ANY $\widetilde{E} = \sum_{m=0}^{d-1} E_m \varepsilon^m \in M_n(A)[\varepsilon]/(\varepsilon^d)$ and $\widetilde{F} = \sum_{m=0}^{d-1} F_m \varepsilon^m \in \bigoplus_{m=0}^{d-1} \varepsilon^m M_n(B_m)$, the left and right pullback forms $\widetilde{\Omega}_L(\widetilde{U}, \widetilde{V}) := \widetilde{\omega}(\widetilde{U}(\widetilde{E}, \widetilde{F}), \widetilde{V}(\widetilde{E}, \widetilde{F}))$ and $\widetilde{\Omega}_T(\widetilde{U}, \widetilde{V}) := \widetilde{\omega}((\widetilde{E}, \widetilde{F})\widetilde{U}, (\widetilde{E}, \widetilde{F})\widetilde{V})$ on $\widetilde{\mathcal{R}}$ satisfy
   $$\widetilde{\Omega}_L(\widetilde{U}, \widetilde{V}) = -\widetilde{\Omega}_T(\widetilde{U}, \widetilde{V}) \qquad \text{IDENTICALLY for all } \widetilde{U}, \widetilde{V} \in \widetilde{\mathcal{R}}.$$
   In particular, $\rho(\operatorname{im} \widetilde{L}) = \rho(\operatorname{im} \widetilde{T})$ identically for all $d \ge 1$ and all fields $K$ (even after arbitrary perturbations $\widetilde{P} = \widetilde{E} + \widetilde{k}$ inside $R_d$!).
5. **Exact Double Obstruction (Wall I):**
   - *(Surjectivity loss):* $\widetilde{\Phi}(\widetilde{X}, \widetilde{Y}) = \widetilde{X}\widetilde{F} - \widetilde{Y}\widetilde{E}$ is strictly lower-triangular in $\varepsilon$; its $\varepsilon^0$-component $\Phi_0(X_0, Y_0) = X_0 F_0 - Y_0 E_0 \in M_n(C_0^\circ)$ sees only $X_0$, so $\operatorname{codim}(\operatorname{im} \widetilde{\Phi}) > 0$ at every row $i$ with $d_0(i) := |A^\circ(i)| + |B_0^\circ(i)| - |C_0^\circ(i)| < 0$.
   - *(Nilpotent collapse):* Even if $d_0(i) \ge 0$ everywhere, unconditional CFZ `k = 1` applied to $(A, B_0)$ forces a tight row $i$ with $d_0(i) = 0$. For generic $(E_0, F_0)$, $\ker \Phi_{0, i} = 0$, forcing EVERY kernel vector in $\ker \widetilde{\Phi}$ at row $i$ to satisfy $(X_0)_i = (Y_0)_i = 0$ (purely nilpotent $\in \varepsilon M_n(R_d)$). Since $\det_{R_d}(P_0 + \varepsilon N) \equiv \det_K(P_0) \pmod{\varepsilon}$, such perturbations cannot alter invertibility over $K$ and leave $\det(\widetilde{P})$ trivially constant on tight rows.

**Proof.**
(1)–(3): $\widetilde{\omega}$ pairs $\varepsilon^m$ with $\varepsilon^{d-1-m}$, which is nondegenerate and alternating since $\operatorname{tr}(XY - YX) = 0$ on diagonal entries. For $\widetilde{x}, \widetilde{x}' \in \widetilde{\mathcal{X}}$, the $\varepsilon^{d-1}$-coefficient of $\widetilde{X}\widetilde{Y}' - \widetilde{Y}\widetilde{X}'$ is $\sum_{m=0}^{d-1} (X_m Y'_{d-1-m} - Y_m X'_{d-1-m})$. Every term lies in $M_n(A^\circ B_{d-1-m}^\circ) + M_n(B_m^\circ A^\circ)$; since $A^\circ \cap (B_k^\circ)^T = \emptyset$ for all $k$, every diagonal entry is identically $0$, so its trace is $0$.  
(4): Because $R_d$ is commutative, matrix trace over $R_d$ is cyclic: $\operatorname{tr}_{R_d}(M_1 M_2) = \operatorname{tr}_{R_d}(M_2 M_1)$, hence its $\varepsilon^{d-1}$-coefficient $\operatorname{tr}_{\varepsilon^{d-1}}$ is also cyclic! Therefore,
$$\widetilde{\Omega}_T(\widetilde{U}, \widetilde{V}) = \operatorname{tr}_{\varepsilon^{d-1}}\bigl(\widetilde{E}\widetilde{U}\widetilde{F}\widetilde{V} - \widetilde{F}\widetilde{U}\widetilde{E}\widetilde{V}\bigr) = \operatorname{tr}_{\varepsilon^{d-1}}\bigl(\widetilde{U}\widetilde{F}\widetilde{V}\widetilde{E} - \widetilde{U}\widetilde{E}\widetilde{V}\widetilde{F}\bigr) = -\widetilde{\Omega}_L(\widetilde{U}, \widetilde{V}).$$
(5): Immediate from $[\widetilde{X}\widetilde{F} - \widetilde{Y}\widetilde{E}]_{\varepsilon^0} = X_0 F_0 - Y_0 E_0$ and $\ker \Phi_{0, i} = 0$ whenever $|A^\circ(i)| + |B_0^\circ(i)| = |C_0^\circ(i)|$ at generic $(E_0, F_0)$. $\square$

*(Exact verification: `CHECK 1` of `w2_a_blue_verify_exact.py` confirms exact isotropy, entrywise $G_L + G_T \equiv 0$, and nilpotent collapse on `C_4, C_5, Asym4` for $d = 2, 3$ over $p \in \{10007, 1000003\}$.)*

---

### Theorem E1.2 (Filtered 2-Channel Coupling `1A` — Exact Minimal $n = 4$ Left-Right Rank Separation)
In Construction `1A`, we feed $X_1 F_{01}$ ($F_{01} \in M_n(B_0)$) into $\mathcal{Z}_0$ inside $\operatorname{ChanVec}(V, 2, K)$ with standard diagonal pairing $M = I_2$:
$$D^{(0)} = \bigl((E_{00}, F_{00}),\; (0, F_{01})\bigr), \qquad D^{(1)} = \bigl((E_{10}, F_{10}),\; (E_{11}, F_{11})\bigr),$$
where $E_{ab} \in M_n(A)$, $F_{00}, F_{01} \in M_n(B_0)$, and $F_{10}, F_{11} \in M_n(B_1)$. By Lemma E1.0, `1A` satisfies prefix surjectivity on both slots.

**Statement (Wall III — Exact Left-Right Rank Asymmetry).** On the explicit $n = 4$ compatible nested triple ($A \cap B_1^T = \Delta$, $\Delta \subseteq B_0 \subseteq B_1$):
$$A = \begin{pmatrix}1&0&0&0\\0&1&1&0\\1&0&1&0\\0&1&1&1\end{pmatrix}, \quad B_0 = \begin{pmatrix}1&0&0&0\\1&1&0&0\\0&0&1&0\\0&0&0&1\end{pmatrix}, \quad B_1 = \begin{pmatrix}1&1&0&1\\1&1&1&0\\1&0&1&0\\0&1&1&1\end{pmatrix},$$
for generic $(E, F)$ over $p \in \{10007, 1000003\}$:
- on $(A, B_0, B_1)$: $\bigl(\rho(\operatorname{im} L_D),\; \rho(\operatorname{im} T_D)\bigr) = (8, 10)$;
- on the transposed triple $(A^T, B_0^T, B_1^T)$: $\bigl(\rho(\operatorname{im} L_D),\; \rho(\operatorname{im} T_D)\bigr) = (10, 8)$.

Thus generic filtered $d$-channel coupling violates $\rho(\operatorname{im} L_D) \le \rho(\operatorname{im} T_D)$ right at the basepoint (matching the $(16, 14)$ rank-asymmetry phenomenon in `DATG/Core/SymplecticChannels.lean` Section 4).

*(Exact verification: `CHECK 2` of `w2_a_blue_verify_exact.py` confirms `(8, 10)` and `(10, 8)` across 5 independent draws for each of $p = 10007$ and $p = 1000003$.)*

---

### Theorem E1.3 (All-$d$ Symmetric-$F$ Shared-$E_0$ Diagonal-Channel Lift — Exact $\Omega_L = -\Omega_T$ & Wall II Perturbation Jump)
To cure Wall I (surjectivity) AND Wall III (basepoint asymmetry) **simultaneously for ALL $d \ge 1$**, define in $\operatorname{ChanVec}(V, d, K)$ with standard diagonal pairing $M = I_d$:
- Isotropic subspace $\mathcal{X} := \bigoplus_{j=0}^{d-1} \bigl(M_n(A^\circ) \oplus M_n(B_j^\circ)\bigr)$;
- Target spaces $\mathcal{Z}_a := M_n(C_a^\circ)$ with $\mathcal{R}_a := \operatorname{traceOrth}(\mathcal{Z}_a)$ ($0 \le a < d$);
- Data tuple $D = (D^{(0)}, \dots, D^{(d-1)})$ with **one shared matrix** $E_0 \in M_n(A)$ and a **symmetric array** $F_{a, j} = F_{j, a} \in M_n(B_{\min(a, j)})$:
  $$D^{(a)}_j := \bigl(\delta_{a, j} E_0,\; F_{a, j}\bigr) \qquad (0 \le a, j < d).$$

**Statement.** For EVERY $d \ge 1$, EVERY field $K$, EVERY subspaces $\mathcal{R}_0, \dots, \mathcal{R}_{d-1} \le M_n(K)$, EVERY $E_0 \in M_n(A)$, and EVERY symmetric family $F_{a, j} = F_{j, a} \in M_n(B_{\min(a, j)})$:
1. **Exact Channel Support & Prefix Surjectivity:** For all $x = ((X_j, Y_j))_{j=0}^{d-1} \in \mathcal{X}$,
   $$\Phi_a(x) := [x, D^{(a)}]_{I_d} = \Bigl(\sum_{j=0}^{d-1} X_j F_{a, j}\Bigr) - Y_a E_0 \in M_n(C_a^\circ), \qquad [D^{(a)}, x]_{I_d} = E_0 Y_a - \sum_{j=0}^{d-1} F_{a, j} X_j \in M_n(C_a^\circ).$$
   Every $X_0, \dots, X_{d-1}$ feeds into every slot $\mathcal{Z}_a$, satisfying Lemma E1.0 on all subsets $I \subseteq \{0, \dots, d-1\}$.
2. **Exact Basepoint Commutant & Invertibility at $E_0 = I$:**
   $$[D^{(a)}, D^{(b)}]_{I_d} = E_0 F_{b, a} - F_{a, b} E_0 = [E_0, F_{a, b}].$$
   In particular, at $E_0 = I \in M_n(A)$: $[D^{(a)}, D^{(b)}]_{I_d} = 0$ **identically for all $a, b$**, `oddStack D = I_{dn}`, and `diagVertexBlock D i = I_d` are all invertible!
3. **Exact All-$d$ Left-Right Symplectic Symmetry ($\Omega_L = -\Omega_T$):**
   For ALL $U = (U_0, \dots, U_{d-1}), V = (V_0, \dots, V_{d-1}) \in \bigoplus_{a=0}^{d-1} \mathcal{R}_a$,
   $$\Omega_L(U, V) = \sum_{a, b = 0}^{d-1} \operatorname{tr}\bigl(U_a E_0 V_b F_{a, b} - U_a F_{a, b} V_b E_0\bigr) = -\Omega_T(U, V).$$
   Hence $\rho(\operatorname{im} L_D) = \rho(\operatorname{im} T_D)$ **identically over EVERY field $K$ and ALL $d \ge 1$**!
4. **Exact Wall II Obstruction (Commutant Shortfall vs. Perturbation Rank Jump):**
   - *(a) Restricted commutant shortfall:* Keeping $P$ inside the symmetric shared-$P_0$ locus $P^{(a)}_j = (\delta_{a, j} P_0, Q_{a, j})$ ($Q_{a, j} = Q_{j, a}$) imposes $P_0 F_{a, b} = Q_{a, b} E_0$ for all $0 \le a \le b < d$, which has only $1\,|A(i)|$ (not $d\,|A(i)|$) odd degrees of freedom at row $i$ against $\sum_{a \le b}(|C_a(i)| - |B_a(i)|)$ constraints.
   - *(b) Unconstrained perturbation rank jump:* Plugging $P_0 = E = D$ into `cyclic_support_card_le` and perturbing $P = D + k$ ($k \in \ker \Phi$) moves $P$ off the symmetric shared-$E_0$ locus and causes $\rho(\operatorname{im} L_P)$ to jump **strictly above** $\rho(\operatorname{im} T_D)$! Explicitly on `G6_bip` ($d = 2$, $B_0 = A$, $B_1 = A^2$, over $p \in \{10007, 1000003\}$):
     - at $E_0 = I$: $\rho(\operatorname{im} L_D) = \rho(\operatorname{im} T_D) = 0$, whereas $\rho(\operatorname{im} L_{D+k}) = 6 > 0$;
     - at generic $E_0 \in M_n(A)$: $\rho(\operatorname{im} L_D) = \rho(\operatorname{im} T_D) = 8$, whereas $\rho(\operatorname{im} L_{D+k}) = 12 > 8$ (and $\rho(\operatorname{im} T_{D+k}) = 14 \neq 12$).
5. **Exact `1B+` Anti-Commutator Obstruction ($E_1 \neq 0, F_{01} \neq 0$):**
   In the cross-coupled variant `1B+` ($M_{\mathrm{cross}} = \begin{pmatrix}0&1\\1&0\end{pmatrix}$, $D^{(0)} = ((0, F_{01}), (E_0, F_0))$, $D^{(1)} = ((E_0, F_0), (E_1, F_1))$), direct trace expansion yields the exact identity
   $$(\Omega_L + \Omega_T)\bigl((U_0, U_1), (V_0, V_1)\bigr) = -\operatorname{tr}\bigl(U_0 (F_{01} V_1 E_1 + E_1 V_1 F_{01})\bigr) + \operatorname{tr}\bigl(U_1 (E_1 V_0 F_{01} + F_{01} V_0 E_1)\bigr),$$
   which vanishes identically iff $E_1 = 0$ (recovering our $d = 2$ Symmetric-$F$ theorem via relabeling $F_{00} = F_{01}$, $F_{01} = F_0$, $F_{11} = F_1$) or $F_{01} = 0$ (recovering $R_2$ Frobenius).

**Proof of (3).** Compute $(L_D(U))_j = \bigl(U_j E_0,\; \sum_{a=0}^{d-1} U_a F_{a, j}\bigr)$ and $(T_D(U))_j = \bigl(E_0 U_j,\; \sum_{a=0}^{d-1} F_{a, j} U_a\bigr)$. Using $F_{a, b} = F_{b, a}$ and cyclic invariance of trace $\operatorname{tr}(XY) = \operatorname{tr}(YX)$:
$$\Omega_L(U, V) = \sum_{j=0}^{d-1} \operatorname{tr}\Bigl(U_j E_0 \sum_{b=0}^{d-1} V_b F_{b, j} - \sum_{a=0}^{d-1} U_a F_{a, j} V_j E_0\Bigr) = \sum_{a, b = 0}^{d-1} \operatorname{tr}\bigl(U_a E_0 V_b F_{a, b} - U_a F_{a, b} V_b E_0\bigr),$$
$$\Omega_T(U, V) = \sum_{a, b = 0}^{d-1} \operatorname{tr}\bigl(E_0 U_a F_{a, b} V_b - F_{a, b} U_a E_0 V_b\bigr) = \sum_{a, b = 0}^{d-1} \operatorname{tr}\bigl(U_a F_{a, b} V_b E_0 - U_a E_0 V_b F_{a, b}\bigr) = -\Omega_L(U, V). \qquad \square$$

### Summary Table: The All-$d$ Symplectic Lift Quadrilemma

| Bilinear Lift Architecture | (A) Prefix Surjectivity (`codim Φ = 0`) | (B) Full $d\|A^\circ\|$-Capacity Non-Nilpotent $P$ | (C1) Basepoint $\rho(L_E) = \rho(T_E)$ | (C2) Perturbed $\rho(L_P) \le \rho(T_E)$ | Exact Wall |
| :--- | :---: | :---: | :---: | :---: | :--- |
| **Frobenius $R_d = K[\varepsilon]/(\varepsilon^d)$** (Thm E1.1) | **NO** ($d_0 < 0$) | **NO** (nilpotent at $d_0 = 0$) | **YES** ($\Omega_L = -\Omega_T$) | **YES** (in $R_d$) | **Wall I:** Lower-triangularity & nilpotency |
| **Symmetric-$F$ Shared-$E_0$** (Thm E1.3, all $d$) | **YES** (Lem E1.0) | **NO** (sym: $1\|A\|$) / **YES** (free $k$) | **YES** ($\Omega_L = -\Omega_T$) | **NO** (`G6_bip`: `0->6`, `8->12`) | **Wall II:** Commutant shortfall / rank jump off locus |
| **Generic Filtered `1A`** (Thm E1.2) | **YES** (Lem E1.0) | **YES** | **NO** (`Asym4`: `8 vs 10`, `10 vs 8`) | **NO** | **Wall III:** Basepoint left-right rank asymmetry |
| **Ordinary $2nr \times 2nr$ Block Lift** | Layer 0 only | Layer 0 only | **YES** ($\Omega_L = -\Omega_T$) | **YES** | **Wall IV:** $\widetilde{A}_{10} = 0$ drops $\|A^\circ\|$ on Layer 1 |

**Strategic Takeaway for Universal Coupled CFZ:** No static bilinear channel lift inside `ChanVec(V, d, K)` can simultaneously satisfy `(A) + (B) + (C1) + (C2)` for general nested chains. A successful algebraic proof of Universal Coupled CFZ must either: (i) replace static rank dominance $\rho(L_P) \le \rho(T_E)$ with an **intrinsic non-commutative / matrix-bundle / Quillen-type determinant invariant** (e.g., over non-commutative polynomial rings or a sequence of $d$ coupled Grassmannian/plücker projections), OR (ii) prove a **quantitative upper bound on the perturbation rank jump** $\rho(L_{D+k}) - \rho(T_D) < 2\,|\text{cyclicVerts}|$ inside Theorem E1.3 (notice that on `G6_bip`, $|\text{cyclicVerts}|$ is small only because `G6_bip` is NOT a counterexample; on a hypothetical counterexample $(\star_d)$, EVERY row has $\ker \Phi_i \neq 0$, so $|\text{cyclicVerts}| = n$!).

---

## ENGINE 2 — Acyclic Local-Sink Obstruction, Exact Cycle Telescoping, & Eulerian Circulation Duality

Let $A$ be a $C_3$-free oriented digraph on $V$ with positive weights $w : V \to \mathbb{R}_{>0}$, and shells $N_v = N^+_A(v)$, $S_v = N^2_A(v) \setminus (N_v \cup \{v\})$, $T_v = N^3_A(v) \setminus (N_v \cup S_v \cup \{v\})$. Recall for $z \in \{0, 1\}^S$ (encoded by $U_x := \{j \in S_x : z_{x, j} = 1\} \subseteq S_x$):
$$\operatorname{payoff}_v(z) = w(N_v) - w(S_v \setminus U_v) - w\Bigl(\Bigl((U_v A) \cup \bigcup_{x \in N_v} U_x\Bigr) \cap T_v\Bigr).$$

### Theorem E2.1 (1-Variable Arc Collapse & Structural Acyclic Local-Sink Obstruction)
1. **Arc Shell Disjointness & 1-Variable Collapse:** For any directed arc $u \to v \in A$ in a $C_3$-free digraph, $u \notin N_v \cup S_v$, $N_v \subseteq N_u \cup S_u$, $S_v \subseteq N_u \cup S_u \cup T_u$, and
   $$\min_{\alpha \in [0, 1]} \max_{z \in [0, 1]^S} \bigl(\alpha \operatorname{payoff}_u(z) + (1-\alpha)\operatorname{payoff}_v(z)\bigr) = \min_{\alpha \in [0, 1]} \max_{W_1 \subseteq S_v \cap T_u} \bigl(\alpha A_{u \to v}(W_1) + (1-\alpha) B_{u \to v}(W_1)\bigr),$$
   where $A_{u \to v}(W_1) := \max_{U \subseteq S_u} \bigl(w(N_u) - w(S_u \setminus U) - w((U A \cap T_u) \cup W_1)\bigr)$ (monotone decreasing in $W_1$) and $B_{u \to v}(W_1) := \max_{W_0 \subseteq S_v \setminus T_u} \bigl(w(N_v) - w(S_v \setminus (W_0 \cup W_1)) - w((W_0 \cup W_1) A \cap T_v)\bigr)$. On any `(M_single)`-failing instance ($\min_i \operatorname{singleMax}_i > 0$), any winning arc MUST satisfy $B_{u \to v}(\emptyset) \le 0$ and $A_{u \to v}(U_v^* \cap T_u) \le 0$.
2. **Acyclic Local-Sink / Local-Source Decoupling Obstruction:** Let $K \subseteq V$ be ANY nonempty subset inducing an **acyclic** subdigraph of $A$ (in a $C_3$-free oriented digraph, this includes **EVERY** subset of size $|K| \le 3$!). Then $K$ admits both:
   - a **local sink** $s \in K$ with $N_s \cap K = \emptyset$ (so $s$ receives ZERO Type-2 coupling from any vertex in $K$ once $z_x = 0$ for $x \notin K$); and
   - a **local source** $r \in K$ with $N^-_r \cap K = \emptyset$ (so none of $r$'s positive variables $z_{r, j}$ are cancelled by any vertex in $K$).
   
   *Structural Explanation of W2-A-RED's $k_{\min} = 4$ Witness on `H_2`:* Because every $K$ with $|K| \le 3$ is acyclic in a $C_3$-free digraph, at least one vertex in $K$ is completely deprived of Type-2 coupling while at least one vertex pays no Type-2 cancellation. A **directed 4-cycle** $C_4$ is the minimal support in a $C_3$-free digraph where EVERY vertex simultaneously has both an in-neighbor and an out-neighbor inside the support — AND in any $C_3$-free digraph, **every directed $C_4$ is automatically chordless** (a chord $v_0 \to v_2$ creates $v_0 \to v_2 \to v_3 \to v_0$, and $v_2 \to v_0$ creates $v_0 \to v_1 \to v_2 \to v_0$).

---

### Theorem E2.2 (Exact Arc, Directed $k$-Cycle Telescoping, & Eulerian Circulation Duality Identities)
1. **Exact $\alpha = 1/2$ Arc-Cancellation Identity & Decoupled Bound `C1`:** For any arc $u \to v \in A$ and any binary $(U, W) \subseteq S_u \times S_v$, splitting $W = W_0 \sqcup W_1$ with $W_1 = W \cap T_u$ and $W_0 = W \setminus T_u$:
   $$\operatorname{payoff}_u(U, W) + \operatorname{payoff}_v(W) = \bigl[w(N_u) - w(S_u \setminus U) - w((U A \cap T_u) \setminus W_1)\bigr] + \bigl[w(N_v) - w(S_v) + w(W_0) - w((W_0 \cup W_1) A \cap T_v)\bigr].$$
   Hence $\max_z (\operatorname{payoff}_u + \operatorname{payoff}_v) \le D_1(u \to v) + D_2(u \to v) \le w(N_u) + w(N_v) - w(S_v \cap T_u) =: C_0(u \to v)$, where
   $$D_1(u \to v) := \max_{U \subseteq S_u} \bigl(w(N_u) - w(S_u \setminus U) - w((UA \cap T_u) \setminus S_v)\bigr), \quad D_2(u \to v) := \max_{W_0 \subseteq S_v \setminus T_u} \bigl(w(N_v) - w(S_v) + w(W_0) - w(W_0 A \cap T_v)\bigr).$$
2. **Exact Directed $k$-Cycle Telescoping Identity (NEW!):** Let $C = (v_0 \to v_1 \to \dots \to v_{k-1} \to v_0)$ be ANY directed $k$-cycle in a $C_3$-free digraph $A$, and let $z \in \{0, 1\}^S$ satisfy $z_x = 0$ for all $x \notin C$ (which only increases $\sum_{i=0}^{k-1} \operatorname{payoff}_{v_i}(z)$). Write $U_i := \{j \in S_{v_i} : z_{v_i, j} = 1\}$, $U_i^{(1)} := U_i \cap T_{v_{i-1}}$, $U_i^{(0)} := U_i \setminus T_{v_{i-1}}$, and $P_i(U) := \bigl((U_i A) \cup \bigcup_{x \in N_{v_i} \cap C} U_x\bigr) \cap T_{v_i} \supseteq U_{i+1}^{(1)}$ (indices mod $k$). Then:
   $$\sum_{i=0}^{k-1} \operatorname{payoff}_{v_i}(z) = \sum_{i=0}^{k-1} \Bigl[ w(N_{v_i}) - w(S_{v_i}) + w\bigl(U_i \setminus T_{v_{i-1}}\bigr) - w\bigl(P_i(U) \setminus U_{i+1}^{(1)}\bigr) \Bigr].$$
   **Proof.** Since $v_{i+1} \in N_{v_i} \cap C$, $U_{i+1}^{(1)} = U_{i+1} \cap T_{v_i} \subseteq P_i(U)$, so $w(P_i(U)) = w(U_{i+1}^{(1)}) + w(P_i(U) \setminus U_{i+1}^{(1)})$. Writing $w(S_{v_i} \setminus U_i) = w(S_{v_i}) - w(U_i^{(0)}) - w(U_i^{(1)})$ and summing over $i \in \mathbb{Z}_k$, the coupled terms telescope identically: $\sum_{i=0}^{k-1} (w(U_i^{(1)}) - w(U_{i+1}^{(1)})) = 0$. $\square$
3. **Eulerian Circulation Duality Bound (NEW!):** Let $f : A \to \mathbb{R}_{\ge 0}$ be ANY nonzero circulation ($\sum_{u \in N^-_v} f(u, v) = \sum_{x \in N^+_v} f(v, x) =: \lambda_v$ for all $v \in V$, normalized so $\sum_v \lambda_v = 1$). Then:
   $$\max_{z \in [0, 1]^S} \sum_{v \in V} \lambda_v \operatorname{payoff}_v(z) \le \sum_{(u, v) \in A} f(u, v) \Bigl(w(N_u) - w(S_v \cap T_u)\Bigr).$$
   **Proof.** For each $u \in V$ and $k \in T_u$, since $\lambda_u = \sum_{v \in N^+_u} f(u, v)$ and $(v, k) \in \Gamma_{u, k}$ whenever $v \in N^+_u$ and $k \in S_v$, we have $\lambda_u \max_{e \in \Gamma_{u, k}} z_e \ge \sum_{v \in N^+_u : k \in S_v} f(u, v) z_{v, k}$. Substituting into $\sum_v \lambda_v \operatorname{payoff}_v(z)$, re-indexing $(u, v)$, and cancelling the matching $f(u, v) w_k z_{v, k}$ terms on $k \in S_v \cap T_u$ leaves only $\sum_{(u, v) \in A} f(u, v) \sum_{k \in S_v \setminus T_u} w_k z_{v, k} \le \sum_{(u, v) \in A} f(u, v) w(S_v \setminus T_u)$, which combined with $\sum_{(u, v)} f(u, v) (w(N_u) - w(S_v))$ equals $\sum_{(u, v) \in A} f(u, v)(w(N_u) - w(S_v \cap T_u))$. $\square$

   **Corollary (One-Line Cycle Certification of `(M)`):** Whenever a $C_3$-free weighted digraph $(A, w)$ contains ANY directed cycle $C = (v_0 \to \dots \to v_{k-1} \to v_0)$ with $\sum_{i=0}^{k-1} w(N_{v_i}) \le \sum_{i=0}^{k-1} w(S_{v_{i+1}} \cap T_{v_i})$, the uniform measure on $C$ unconditionally certifies Statement `(M)` (hence Weighted `SNC_3` and `CH(3)`!).
   *Exact Verified Certificates (`CHECK 4`):*
   - `G6_bip`, $w = [3,3,3,1,1,1]$: $C_4 = (0, 3, 1, 5) \implies -4 \le 0$;
   - `N3_RED`, $w = [4,1,7,13,8,1,1,1,24,12,1]$: $C_4 = (0, 1, 5, 9) \implies -26 \le 0$;
   - `N3_BLUE`, $w = [46,50,42,1,191,106,1,403,1,78,85]$: $C_4 = (0, 4, 8, 10) \implies -550 \le 0$;
   - `K_{5,5}(d_H = 3)`, $w = [5,5,5,5,5,2,2,2,2,2]$: $C_4 = (0, 5, 1, 8) \implies -6 \le 0$;
   - `C_7(1, 2)`, $w = [1,10,1,1,8,2,4]$: step-$+2$ Hamiltonian $C_7 = (0, 2, 4, 6, 1, 3, 5) \implies 0 \le 0$ (identically $0$ for EVERY $w > 0$ on $C_7(1, 2)$!).

---

### Theorem E2.3 (Exact Rational Separations & Selector Scoreboard)
1. **Exact Refutation of Fixed $\alpha = 1/2$ Single-Arc Duality Alone (`CHECK 5`):** On the vertex-transitive circulant $C_7(1, 2)$ with $w = [1, 10, 1, 1, 8, 2, 4]$ ($\sum w = 27$), exhaustive binary enumeration proves that **all 14 directed arcs** satisfy $\max_z (\operatorname{payoff}_u(z) + \operatorname{payoff}_v(z)) \ge +1 > 0$, while $\min_i \operatorname{singleMax}_i(w) = -3 < 0$.
2. **Exact Refutation of Crude Single-Arc Bound `C0` While `C1` Holds (`CHECK 5`):** On $K_{5,5}(d_H = 3)$ with $w = [5,5,5,5,5,2,2,2,2,2]$ ($\sum w = 35$), $\min_i \operatorname{singleMax}_i(w) = +2 > 0$ and **all 25 arcs** have $C_0(u \to v) \ge +1 > 0$, whereas $\min C_1(u \to v) = -1 \le 0$, $\min C_2(1/2) = -3 \le 0$, and the $C_4$ circulation bound is $-6 \le 0$.
3. **Empirical Selector & CFZ-Star Feedback Summary (Historical Record on Pre-`G8_marc` Benchmark Suite):**
   Across `509` weighted SC $C_3$-free instances (exhaustive all `80` non-isomorphic SC $C_3$-free hosts on $n \in \{4, 5, 6\}$ + structured hosts + `300` random weighted $n = 7..11$ hosts) and `13` hard `(M_single)`-failing instances (`G6_bip`, `G6_T2`, `G6_T2T2`, `G6_C4`, 4 distinct `N3`, 3 distinct `RandHard_9_1`):
   - **CFZ-Star Feedback (`S12c`, `S13`):** Taking $z^* = (U_1^*, \dots, U_n^*)$ from each vertex's single-vertex maximizer and invoking unconditional CFZ `k = 1` produces $u^*$ with $\operatorname{payoff}_{u^*}(z^*) \le 0$ solely via Type-2 coupling from $N_{u^*}$ (`100%` hit rate on all `509` broad + `13/13` hard instances for star LP on $\{u^*\} \cup N_{u^*}$ and heaviest Type-2 contributor $u^* \to v^*$ on the `13` hard instances; note that W2-A-RED's `G8_marc` and `H_2` show that on general $n \ge 8$ hosts the feedback must close into a **cycle** such as $C_4$ rather than terminating at a single arc!).

---

## ENGINE 3 — Unconditional Weighted Harmonic Arc Theorem, Real-Weighted `SNC_3` on Diam-$\le 3$ $K_{H, L}$, & Bipartite No-Split Theorems

### Theorem E3.1 (3-Line Weighted Harmonic Arc Theorem — Unconditional)
1. **General Sink-Free Digraphs:** For ANY finite digraph $(V, A)$ with $N^+_u \neq \emptyset$ for all $u \in V$ and ANY $w : V \to \mathbb{R}_{>0}$,
   $$\sum_{(u, v) \in A} w(u) w(v) \Bigl(\frac{1}{w(N^+_u)} - \frac{1}{w(N^-_v)}\Bigr) = \sum_{u \in V} w(u) - \sum_{v : N^-_v \neq \emptyset} w(v) = w\bigl(\{v \in V : N^-_v = \emptyset\}\bigr) \ge 0.$$
   Hence there exists a directed arc $(u, v) \in A$ with $w(N^+_u) \le w(N^-_v)$.
2. **Oriented Bipartite Digraphs:** For ANY oriented bipartite digraph $(H \sqcup L, P \cup Q)$ ($P \subseteq H \times L$, $Q \subseteq L \times H$, $P \cap Q^T = \emptyset$) with $Q(\ell) \neq \emptyset$ for all $\ell \in L$, $P(h) \neq L$ for all $h \in H$, and positive weights $w : H \sqcup L \to \mathbb{R}_{>0}$ ($W_H := w(H)$, $W_L := w(L)$, $x_h := w(P(h))/W_L$, $y_\ell := w(Q(\ell))/W_H$),
   $$\sum_{(\ell, h) \in Q} w(\ell) w(h) \Bigl(\frac{1}{y_\ell} - \frac{1}{1 - x_h}\Bigr) = W_H W_L - W_L \sum_{h \in H} w(h)\,\frac{w(Q^-(h))}{w(L \setminus P(h))} \ge W_H W_L - W_L W_H = 0,$$
   with **exact equality $= 0$** whenever $(H \sqcup L, P \cup Q)$ is complete oriented bipartite ($Q^-(h) = L \setminus P(h)$). Hence there exists $(\ell, h) \in Q$ such that
   $$x_h + y_\ell \le 1. \qquad \square$$

---

### Theorem E3.2 (Unconditional Real-Weighted `SNC_3` on ALL Diameter-$\le 3$ Complete Oriented Bipartite Digraphs — 10-Line Elementary Proof!)
**Statement.** Let $G = (H \sqcup L, P \cup Q)$ be ANY complete oriented bipartite digraph of diameter $\le 3$ and let $w : H \sqcup L \to \mathbb{R}_{>0}$ be ANY positive real weight function. Then there exists $v \in H \sqcup L$ such that
$$(M_3 w)_v := 2 w(N_v) - w(S_v) - w(T_v) \le 0.$$

**Proof.** Swap $H$ and $L$ if necessary so that $W_H := w(H) \ge w(L) =: W_L > 0$. Because $G$ is complete oriented bipartite of diameter $\le 3$:
- Every $h \in H$ has $N_h = P(h) \neq \emptyset$, $S_h = H \setminus \{h\}$ (even distance $\le 3 \implies 2$), and $T_h = L \setminus P(h)$ (odd distance $\le 3$ and $\neq 1 \implies 3$). With $x_h := w(P(h))/W_L \in (0, 1)$,
  $$(M_3 w)_h = 2 x_h W_L - (W_H - w(h)) - (1 - x_h) W_L = (3 x_h - 1) W_L - W_H + w(h).$$
- Symmetrically, every $\ell \in L$ has $N_\ell = Q(\ell) \neq \emptyset$, $S_\ell = L \setminus \{\ell\}$, $T_\ell = H \setminus Q(\ell)$, and with $y_\ell := w(Q(\ell))/W_H \in (0, 1)$,
  $$(M_3 w)_\ell = (3 y_\ell - 1) W_H - W_L + w(\ell).$$

By Theorem E3.1(2), pick an arc $(\ell, h) \in Q$ with $x_h + y_\ell \le 1$.

- **Case 1 ($y_\ell \le 1/2$):** Since $(\ell, h) \in Q$, we have $h \in Q(\ell) \implies w(h) \le y_\ell W_H$, and $\ell \notin P(h) \implies w(\ell) \le (1 - x_h) W_L$. Adding $(M_3 w)_h + (M_3 w)_\ell$:
  $$(M_3 w)_h + (M_3 w)_\ell = (3 x_h - 2) W_L + (3 y_\ell - 2) W_H + w(h) + w(\ell) \le (2 x_h - 1) W_L + 2(2 y_\ell - 1) W_H.$$
  Using $x_h \le 1 - y_\ell \implies 2 x_h - 1 \le -(2 y_\ell - 1)$:
  $$(M_3 w)_h + (M_3 w)_\ell \le (2 y_\ell - 1)(2 W_H - W_L) \le 0,$$
  since $2 y_\ell - 1 \le 0$ and $2 W_H - W_L \ge W_H > 0$. Thus $\min\bigl((M_3 w)_h, (M_3 w)_\ell\bigr) \le 0$.

- **Case 2 ($y_\ell > 1/2$):** Then $x_h \le 1 - y_\ell < 1/2$. Pick any $\ell' \in P(h)$ (nonempty by diameter $\le 3$). Since $(h, \ell') \in P$ and $G$ is oriented, $w(\ell') \le x_h W_L$ and $h \notin Q(\ell') \implies y_{\ell'} W_H \le W_H - w(h)$. Hence:
  $$(M_3 w)_{\ell'} = 3(y_{\ell'} W_H) - W_H - W_L + w(\ell') \le 2 W_H - 3 w(h) - W_L + x_h W_L.$$
  Forming $3(M_3 w)_h + (M_3 w)_{\ell'}$, the $\pm 3 w(h)$ terms cancel **identically**:
  $$3(M_3 w)_h + (M_3 w)_{\ell'} \le (10 x_h - 4) W_L - W_H < W_L - W_H \le 0,$$
  since $10 x_h - 4 < 1$. Thus $\min\bigl((M_3 w)_h, (M_3 w)_{\ell'}\bigr) < 0$. $\square$

*(Exact verification: `CHECK 6` of `w2_a_blue_verify_exact.py` verifies exact `harm_sum == 0` and both Case 1 (`224` hits) and Case 2 (`126` hits) across `350` exact `Fraction` trials on `K33_2, K44_2, K44_3, K55_2, K55_3, K66_3, Paley_K77`.)*

---

### Theorem E3.3 (Bipartite No-Split Theorems & Compatible Bipartite CFZ `k = 1` Lift)
For an oriented bipartite digraph $(H \sqcup L, P \cup Q)$ with $P \cap Q^T = \emptyset$, consider the bipartite split system:
$$(1)\ \forall h \in H,\ w_L((PQP)(h) \setminus P(h)) < w_L(P(h)); \qquad (2)\ \forall (\ell, h) \in Q,\ w_H((PQ)(h) \setminus Q(\ell)) < w_H(Q(\ell)).$$
1. **Diameter-$\le 3$ Complete Oriented Bipartite No-Split:** Impossible by Theorem E3.1(2) (since $(PQP)(h) = L$ and $(PQ)(h) = H$ force $x_h > 1/2$ and $y_\ell > 1/2$ everywhere, contradicting $x_h + y_\ell \le 1$).
2. **Prime-Cyclic $\mathbb{Z}_p$ Unweighted No-Split (Cauchy–Davenport):** For every prime $p$ and nonempty $S_P, S_Q \subseteq \mathbb{Z}_p$ with $S_P \cap (-S_Q) = \emptyset$, `(1)` and `(2)` cannot hold simultaneously.  
   **Proof.** Condition `(1)` forces $|S_P + S_Q + S_P| \le 2|S_P| - 1$. By Cauchy–Davenport, $\min(p, 2|S_P| + |S_Q| - 2) \le 2|S_P| - 1$.
   - If $2|S_P| + |S_Q| - 2 < p$, then $|S_Q| = 1$, say $S_Q = \{q\}$. Because $-q \notin S_P$, $0 \notin S_P + q = S_P + S_Q$, while $S_Q - q = \{0\}$, so $|(S_P + S_Q) \setminus (S_Q - q)| = |S_P| \ge 1 = |S_Q|$, violating `(2)`.
   - If $2|S_P| + |S_Q| - 2 \ge p$, then $p \le 2|S_P| - 1 \implies |S_P| > p/2$, and disjointness $|S_P| + |S_Q| \le p$ forces $|S_Q| < p/2$. Now `(2)` forces $|S_P + S_Q| \le 2|S_Q| - 1 < p$; by Cauchy–Davenport, $|S_P| + |S_Q| - 1 \le 2|S_Q| - 1 \implies |S_P| \le |S_Q|$, contradiction. $\square$
3. **Compatible Bipartite CFZ `k = 1` Lift on $H \sqcup L$:** Setting $A_{\mathrm{bip}} := \Delta \cup P \cup Q$ and $B_{\mathrm{bip}} := \Delta \cup P \cup Q \cup (PQ \setminus \Delta)$ on $H \sqcup L$ gives a **compatible pair** ($A_{\mathrm{bip}} \cap B_{\mathrm{bip}}^T = \Delta$) whose exact row payoffs are:
   - for $h \in H$: $\operatorname{CFZ}_h(A_{\mathrm{bip}}, B_{\mathrm{bip}}; w) = w_L(P(h)) - w_L((PQP)(h) \setminus P(h))$ (exact condition `(1)`!),
   - for $\ell \in L$: $\operatorname{CFZ}_\ell(A_{\mathrm{bip}}, B_{\mathrm{bip}}; w) = w_H(Q(\ell)) - w_H((QPQ)(\ell) \setminus Q(\ell)) - w_L((QP)(\ell) \setminus \{\ell\})$.

   Hence unconditional Weighted CFZ `k = 1` rules out simultaneous positivity of `(1)` on $H$ and $w_H(Q(\ell)) > w_H((QPQ)(\ell) \setminus Q(\ell)) + w_L((QP)(\ell) \setminus \{\ell\})$ on $L$ for **every** oriented bipartite digraph and every weight $w > 0$.  
   *(Computational supplement from `w2_a_blue_bipartite_test.py`: CP-SAT proves full `(1)+(2)` `INFEASIBLE` for uniform $|H|, |L| \le 6$ and weighted $w \in \{1..6\}$ for $|H| \le 4, |L| \le 5$; `0/11,000` random/evolutionary hits.)*

---

## Lean 4.35 Formalization Blueprint (High-Leverage Pure-Mathlib Targets)

All items below are 100% proved, completely gap-free, and slot cleanly into `DATG/Core/` and `DATG/Targets/SNC/` without modifying any existing files:

1. **Immediate Win #1 (`DATG/Targets/SNC/CompleteBipartiteDiam3.lean`, ~70 lines):**
   Formalize **Theorem E3.1 (Weighted Harmonic Arc Lemma)** + **Theorem E3.2 (Unconditional Real-Weighted `SNC_3` on ALL Diameter-$\le 3$ Complete Oriented Bipartite Digraphs)**. Pure `Finset.sum` + `linarith`/`nlinarith`; zero symplectic machinery needed!
2. **Immediate Win #2 (`DATG/Core/CycleCirculationDuality.lean`, ~120 lines):**
   Formalize **Theorem E2.1(2) (Acyclic Local-Sink/Source Lemma)** + **Theorem E2.2(2)–(3) (Exact Directed $k$-Cycle Telescoping Identity & Eulerian Circulation Duality Bound)** + **Chordless $C_4$ Lemma in $C_3$-free Digraphs** directly atop `AdaptiveBBridge.lean`. This builds the exact algebraic backbone for attacking `(M_C4)` / circulation-supported Statement `(M)`!
3. **Immediate Win #3 (`DATG/Core/SymplecticNestedChains.lean`, ~180 lines):**
   Formalize **Lemma E1.0 (Prefix Hall Dominance)** + **Theorem E1.1 (Frobenius $R_d$ $\Omega_L = -\Omega_T$)** + **Theorem E1.3 (All-$d$ Symmetric-$F$ Shared-$E_0$ Identity $\Omega_L = -\Omega_T$ and Basepoint Commutant $[D^{(a)}, D^{(b)}] = 0$ at $E_0 = I$)** directly atop `DATG/Core/SymplecticChannels.lean` — turning our algebraic diagnosis into a reusable kernel-verified symplectic toolkit for Wave-3!
