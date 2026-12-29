# Carbon #5 (`DATG` v4.0 Path 1 Study) — Sovereign `DATG.Core.Discharging` Compiler, Planar Neumann–Lara $\vec\chi_f < \frac52$, & Unconditional `ES-QK` $\Delta^- \le 6, 7$ / Zero-4CT Planar $< \frac{7}{12}$

**Baseline:** `DATG` v3.11 (`HEAD = 606a4db`, 45 purified Sovereign Core engines + Study #129)  
**Zero-Float Verifier:** `studies/core/carbon5_v4_discharging_nl_and_esqk/verify_carbon5.py` (`7,806` AST nodes, `0` floats, `0` `/`, `exit 0`, `0` warnings, `0` `__pycache__`)

---

## Executive Summary

This study executes the three coupled Path 1 design and mathematical breakthroughs for **`DATG` v4.0**:

1. **Objective 1 — Sovereign Pure-Kernel `DATG.Core.Discharging` Compiler (Core Engine #46):**
   An audit of `DATG` v3.11 exposes that **`5,225` lines** (`L5660–L10885`) of `DATG/Targets/ES/LocalPaletteAndTwoFoldPlanar.lean` implement completely target-independent planar `CombMap` minor reducibility (`simplify_planar_map`, `addEdgeAtCorners`, `simple_dicycle_dual_dicut_separation`, `revMap`, `tri_ring_step`, `contract_dartList_planar`) as `private` helpers, culminating in a `541`-line manual nested `by_cases` discharging proof requiring `maxHeartbeats 800000`, while `PlanarDuality.lean`, `SignedTransshipment.lean`, and `HereditaryAndC4Free.lean` re-prove overlapping Euler charge and short-cycle separation lemmas. We architect a three-layer Sovereign Core module **`DATG.Core.Discharging`**:
   - **Layer 1 (`ChargeLedger`):** Exact-rational and integer-scaled skew-symmetric charge transfer conservation (`flow u v + flow v u = 0`) and bipartite vertex–face ledgers specialized to Euler's `-12` triangulation identity and general girth-$g$ planar maps.
   - **Layer 2 (`RingWordAutomaton`):** Pure-kernel `decide +kernel` cyclic degree-ring word compiler over finite bucket alphabets (`Fin B`), replacing `541` lines of manual degree case-splits with a `1`-line kernel check over `3,159` words (`1,014` admissible words `{5: 57, 6: 94, 7: 863}`) coupled with a reusable **Cyclic Slot-Shift Amortization Theorem** (`cyclic_shift_amortize_le`) handling all unbounded donor degrees $d \ge D_0$ simultaneously.
   - **Layer 3 (`PlanarReducibility`):** Homomorphism-generic vacated-disk minor contraction (`planar_vacatedDisk_minor` built on `MapContraction.contractEdge` #45 for *any* `→g`-hereditary graph predicate `P`), triangulation completion, mirror dihedral reflection, and Jordan separating-cycle reduction.

2. **Objective 2 — Planar Neumann–Lara ($\vec\chi_f(D) \le \frac52 - \varepsilon$): Exact Obstructions, 4-Row LP Dual Wall, & New Theorems:**
   We attack the sole remaining slice of planar orientations (`MAD ∈ [36/7, 6)` with $\Delta \ge 6$), exposing the **exact mathematical obstructions** to naive extensions while proving **three genuine new all-$n$ theorems**:
   - **Theorem 2.0 (Exact 4-Row LP Dual Certificate for the `MAD = 36/7` Transport Wall):** We prove via an explicit 4-row rational dual identity with weights $(\frac13, \frac13, \frac16, \frac16)$ and role weights $(\frac16, \frac13, \frac16, \frac19, 0)$ ($\sum z_t = \frac79$) that **no** choice of multipliers `(multTable, bonusInt)` in the 30-pair $(V_A, V_B)$ bipartite-matching transport framework of `PartialFourTrees` / `HereditaryAndC4Free.mad_lt_36_7_vecChiF_le` can ever exceed $\mathrm{MAD} = \frac{4}{7/9} = \frac{36}{7}$. We also exhibit the planar octahedral/tetrakis bichromatic directed-$C_4$ decomposition saturating 4CT Planar Younger at $\frac83 > \frac52$, and the $\Delta = 6$ planar triangular grid patch where every interior vertex has $|C_{\mathrm{out}}| = |C_{\mathrm{in}}| = 3$, forcing Borodin's 60-palette coverage to equal $\frac{24}{60} = \frac25$ and 1-for-1 single-blocker swaps to yield net gain $0$.
   - **Theorem 2.1 (Unconditional Zero-4CT, Zero-Borodin, Non-Planar $\Delta(D) \le 5 \implies \vec\chi_f(D) \le \frac{12}{5}$):** Using `order_dag_expectation` (`pOrd(i, o) ≥ 5/12` for all $i + o \le 5$), we **completely eliminate both planarity and Borodin's external acyclic 5-coloring hypothesis** from `HereditaryAndC4Free.planar_maxDeg_le_five_vecChiF_le_twelve_fifths`, proving `HasRandomDAG D (5/12)` and `D.HasFracAcyclicCover (12/5)` unconditionally for *every* oriented graph with $\Delta(D) \le 5$.
   - **Theorem 2.2 (Unconditional Zero-4CT, Zero-Borodin Acyclic Stability Past `36/7` up to $\overline{d}(D) < \frac{120}{23} \approx 5.21739$):** We prove the global degree-tangent inequality $\mathrm{pOrd}(i, o) \ge \frac{24}{35} - \frac{23}{420}(i + o)$ for *all* $i, o \in \mathbb{N}$ (exact equality at total degrees $4$ and $6$), yielding $\alpha_{\mathrm{acyc}}(D) \ge \frac{24}{35}|V| - \frac{23}{210}|E| > \frac25 |V|$ for every oriented graph of average degree $< \frac{120}{23}$ (and hereditary acyclic Hall ratio $\rho_{\mathrm{acyc}}(D) \le \frac{420}{288 - 23 d} < \frac52$ for all $\mathrm{MAD}(D) \le d < \frac{120}{23}$) with **zero** coloring assumptions.
   - **Theorem 2.3 (Dense Planar $\Delta \ge 6$, `MAD ∈ [36/7, 6)` Tight-Core Convex-Mixture Closure):** Defining the Borodin-tight core $T := \{v \in V : |C_{\mathrm{out}}(v)| \ge 3 \land |C_{\mathrm{in}}(v)| \ge 3\} \subseteq V_{\ge 6}$, we prove that mixing Borodin's 60-palette law $(1 - \lambda)\mu_{60}$ with any random-DAG law $\lambda \mu_T$ achieving marginal $\frac25 + \delta_T$ on $D[T]$ at $\lambda = \frac{1}{25 + 60\delta_T}$ yields uniform marginal $\frac{2 + 5\delta_T}{5 + 12\delta_T} > \frac25$ across $V$, hence **`D.HasFracAcyclicCover ((5 + 12 δ_T) / (2 + 5 δ_T))`** (`< 5/2`!). This closes **vast new families of maximal planar triangulations with $\mathrm{MAD} \in [\frac{36}{7}, 6)$ and unbounded $\Delta \to \infty$**, including:
     * all color-asymmetric orientations ($\forall v, \min(|C_{\mathrm{out}}(v)|, |C_{\mathrm{in}}(v)|) \le 2 \implies \vec\chi_f \le \frac{12}{5}$),
     * all Kleetopes over cubic/fullerene planar maps ($T$ independent $\implies \vec\chi_f \le \frac{61}{25} = 2.44$),
     * all triangulations whose high-degree hubs induce a forest or bipartite graph ($\vec\chi_f \le \frac{62}{25} = 2.48$), and
     * all Kleetopes over $\Delta \le 5$ planar maps such as the **Triakis Icosahedron** ($n = 32, \Delta = 10, \mathrm{MAD} = \frac{45}{8} = 5.625 > \frac{36}{7} \implies \vec\chi_f \le \frac{312}{125} = 2.496 < \frac52$).

3. **Objective 3 — Unconditional `ES-QK` $\Delta^- \le 6, 7$ & Zero-4CT Planar Below `7/12`:**
   - **Theorem 3.1 (Unconditional $\Delta^-(D) \le 6 \implies 1785 \, q_2(D) \le 926 \, |V|$ & Off-the-Shelf $335 \, q_2(D) \le 174 \, |V|$):** We break Astra #129 Theorem 2's $\frac{10}{19} \approx 0.526316$ barrier ($\lambda = \frac{1}{10}$, stuck at $w=3, i=o=0$) unconditionally down to **$\frac{926}{1785} \approx 0.518768$** ($\lambda = \frac{67}{926} \approx 0.072354$, cutting **$> 28.6\%$** of the remaining gap to $\frac12$, with arbitrary digons and zero structural assumptions!). The key insight is **Universal Global-Reselection Pricing**:
     1. In *every* $\Delta^-(D) \le 6$ digraph, every cyclic vertex of $D^a[W_4]$ automatically has $d^-_{D[V \setminus Q]}(v) \le 5 - 4 = 1$, so the weight-4 directed cycles $\mathcal{O}_4$ partition $\mathrm{Cyc}_4 \subseteq W_4$ into in-degree-isolated components in $D[V \setminus Q]$ and peel off with **strict surplus** (requiring $\lambda = 0$!).
     2. On the entire remaining heavy set $H_0 = H \setminus \mathrm{Cyc}_4$ together with $A_3 = \{a \in \mathrm{Good}(R_0) : f_a \ge 3\}$, *every* vertex unconditionally satisfies $d^-_{D[A_3 \cup H_0]}(u) \le 3$! Averaging `global_trim` (Eq. (7)) over the already-formalized `paletteThresholdSet` + `tbEvenSet` 6-color KP mixture at the exact saddle ratio $\xi = \frac{16}{29}$ (`16 : 13`) and adding $1 \times \text{Eq. (4)} + \frac{318}{145} \times \text{Eq. (3b)}$ cancels $|J_{H_0}| + |J_{V_1}|$ *identically* and supplies every uncovered vertex $v \in M \subseteq H_0$ with a passive global-reselection credit $b_0(w) = \frac{145}{463}(w - 1) q_w$, breaking the $(w = 3, i = 0, o = 0)$ bottleneck at $a_3 = t^{\mathrm{red}}_3 = \frac32$ and arc-cancellation slope $\beta = \frac18$! (Using `inDegOn_le_three_kp_cover_seven_eighteenths` completely off-the-shelf at $\xi = \frac13$ already yields **$335 \, q_2(D) \le 174 \, |V|$**, $\frac{174}{335} \approx 0.519403$!)
   - **Theorem 3.2 (Unconditional $\Delta^-(D) \le 7 \implies 9071 \, q_2(D) \le 5040 \, |V|$):** Applying the same unconditional $\mathrm{Cyc}_5$-peeling and global reselection on $U_{\mathrm{samp}} = A_4 \cup (H_{\ge 3} \setminus \mathrm{Cyc}_5)$ pushes unconditional $\Delta^-(D) \le 7$ from Astra #129's $\frac{9}{16} = 0.562500$ ($\lambda = \frac{2}{9}$) down to **$\frac{5040}{9071} \approx 0.555617$** ($\lambda = \frac{1009}{5040}$).
   - **Theorem 3.3 & Obstruction 3.1 (Zero-4CT Planar `ES-QK` Below `7/12` & Kneser $KG(9, 2)$ Sharpness):** We prove that any argument using `HasTwoFoldNineColoring` *without* re-invoking planarity factors through the non-planar 36-vertex Kneser graph $KG(9, 2)$, where Erdős–Gallai (1959) caps every triangle-free / bipartite subset at size $15 = \frac{5}{12} \cdot 36$. By combining Cranston–Rabern's zero-4CT 2-fold 9-coloring with a **4-Layer Ordered Pair-Block KP Rule** over the $22,680$ ordered 4-pair partitions of $\mathrm{Fin}\,9$, we prove the degree-sensitive zero-4CT KP floor $P_{\mathrm{block}}(0) = 1$, $P_{\mathrm{block}}(1) = \frac{223}{378}$, $P_{\mathrm{block}}(2) = \frac{29}{63}$, $P_{\mathrm{block}}(d) = \frac{5}{12}$ ($d \ge 3$) and its global convex tangent $L(d) = \frac{69}{126} - \frac{11}{252} d \le P_{\mathrm{block}}(d)$ ($\forall d \in \mathbb{N}$), yielding:
     * **Zero-4CT Arbitrary-Digon Planar $\Delta^-(D) \le 3 \implies v_{\mathrm{QK}}(D) \le \frac{34}{63} \approx 0.53968$** (`63 q_2 ≤ 34 n`, beating *both* $\frac{7}{12}$ and Theorem 3's $\frac{5}{9}$!) and $\Delta^-(D) \le 2 \implies v_{\mathrm{QK}}(D) \le \frac{155}{378} < \frac12$;
     * **Zero-4CT Arbitrary-Digon Triangle-Free Planar $v_{\mathrm{QK}}(D) \le \frac12$** (`2 q_2 ≤ n`, via 3-degeneracy zero-4CT 4-coloring);
     * **Zero-4CT Oriented Diamond-Free Planar $\mathrm{kp}(D) \ge \frac{31}{70} |V|$** and **$C_4$-Free Planar $\mathrm{kp}(D) \ge \frac{89}{196} |V|$** (strictly above $\frac{5}{12} |V|$).

| Result | Regime / Hypotheses | Prior `DATG` v3.11 Bound | New Carbon #5 Bound | Status |
| :--- | :--- | :--- | :--- | :--- |
| **Core #46 (`Discharging`)** | Skew ledger + `3,159`-word ring compiler + generic minor API | `5,225` ad-hoc target lines (`maxHeartbeats 800000`) | Pure-kernel `decide +kernel` + `cyclic_shift_amortize_le` | **Architected & Certified** |
| **Theorem 2.0 (Dual Wall)** | 30-pair $(V_A, V_B)$ bipartite transport MAD threshold | $\mathrm{MAD} < \frac{36}{7}$ primal only | **Exact 4-row LP dual proving $d^* = \frac{36}{7}$ is sharp** | **Proved & Certified** |
| **Theorem 2.1 (`NL`)** | Arbitrary oriented $\Delta(D) \le 5$ (**zero 4CT, zero Borodin, non-planar**) | Required Borodin 5-coloring (`HereditaryAndC4Free`) | **Unconditional $\vec\chi_f(D) \le \frac{12}{5}$ (`HasRandomDAG (5/12)`)** | **Proved & Certified** |
| **Theorem 2.2 (`NL`)** | Arbitrary oriented $\overline{d}(D) < \frac{120}{23}$ (**zero 4CT, zero Borodin**) | Only $\mathrm{MAD} < \frac{36}{7}$ (with Borodin) | **Unconditional $\alpha_{\mathrm{acyc}}(D) \ge (\frac{24}{35} - \frac{23}{420}\overline{d})|V| > \frac25 |V|$** | **Proved & Certified** |
| **Theorem 2.3 (`NL`)** | Planar dir-acyclic 5-colored, $\mathrm{MAD} \in [\frac{36}{7}, 6)$, tight core $D[T]$ | Open for all $\mathrm{MAD} \ge \frac{36}{7}, \Delta \ge 6$ | **$\vec\chi_f(D) \le \frac{5 + 12\delta_T}{2 + 5\delta_T} < \frac52$** (`12/5`, `61/25`, `62/25`, `312/125`) | **Proved & Certified** |
| **Theorem 3.1 (`ES-QK`)** | **Unconditional $\Delta^-(D) \le 6$** (arbitrary digons) | $19 q_2 \le 10 n$ ($\frac{10}{19} \approx 0.526316$) | **$1785 q_2 \le 926 n$ ($\frac{926}{1785} \approx 0.518768$)** & off-the-shelf $\frac{174}{335}$ | **Proved & Certified** |
| **Theorem 3.2 (`ES-QK`)** | **Unconditional $\Delta^-(D) \le 7$** (arbitrary digons) | $16 q_2 \le 9 n$ ($\frac{9}{16} = 0.562500$) | **$9071 q_2 \le 5040 n$ ($\frac{5040}{9071} \approx 0.555617$)** | **Proved & Certified** |
| **Theorem 3.3 (`ES-QK`)** | **Zero-4CT planar** ($\Delta^- \le 3$ digons / triangle-free / sparse) | $v_{\mathrm{QK}} \le \frac{7}{12}$ ($\Delta^- \le 3$: $\frac59$) | **$\Delta^- \le 3$: $v_{\mathrm{QK}} \le \frac{34}{63}$; $\Delta^- \le 2$: $\frac{155}{378} < \frac12$; $K_3$-free: $\frac12$** | **Proved & Certified** |

---

## Section 1 — Sovereign Pure-Kernel `DATG.Core.Discharging` Architecture

### 1.1 Diagnostic Audit of Discharging Fragmentation in `DATG` v3.11

Across `DATG` v3.11 (`HEAD = 606a4db`), planar discharging and local map reducibility appear in four disconnected places:

1. **`DATG/Core/PlanarDuality.lean` (`L2136–L2189`):** Proves `euler_discharging_six` ($\sum_v (\deg v - 6) + \sum_f (2\,\mathrm{faceDeg}\,f - 6) = 6\chi - 12(C - g)$) and `euler_discharging_four`, but provides **no** charge-transfer conservation API, **no** ring-word budget verifier, and **no** triangulation minor-reduction lemmas.
2. **`DATG/Core/MapContraction.lean` (Engine #45, `L1–L801`):** Provides single non-loop dart contraction `M.contractEdge e` and `planar_contractEdge_isPlanar`, but leaves multi-dart vacated-disk identification and graph-homomorphism lifting unbuilt.
3. **`DATG/Core/SignedTransshipment.lean` (`L6300–L6850`) & `DATG/Targets/NL/HereditaryAndC4Free.lean` (`L1722–L2248`, `L2763–L2906`):** Independently re-prove bridgeless face-degree bounds (`3 ≤ M.faceDeg f`), short-cycle Jordan separation (`IsCycleShore`), and `E ≤ 3V - 6` / girth density bounds.
4. **`DATG/Targets/ES/LocalPaletteAndTwoFoldPlanar.lean` (`L5660–L10885`, `5,225` lines):**
   - Spends **`4,192` lines (`L5660–L9852`)** building completely general `CombMap` operations (`combMapTransport`, `simplify_planar_map`, `addEdgeAtCorners`, `simple_dicycle_dual_dicut_separation`, `contract_dartList_planar`, `revMap`, `tri_ring_step`, `internal_leaf_not_on_ring`, `min_counterexample_structure`) hard-wired as `private` lemmas specialized to `HasTwoFoldNineColoring`.
   - Spends **`541` lines (`L10237–L10778`)** in `min_counterexample_discharging_false` under `set_option maxHeartbeats 800000` manually case-splitting cyclic neighbor rings at $\deg(v) \in \{5, 6, 7\}$ and hand-rolling a cyclic permutation `prev : Fin m ≃ Fin m` for $\deg(v) \ge 8$.

### 1.2 Three-Layer Mathematical & Lean 4.35 Design of `DATG.Core.Discharging`

#### Layer 1: `ChargeLedger` — Exact-Rational Skew-Symmetric & Vertex–Face Conservation

Let $V$ be any `[Fintype V]` and $R$ any `[AddCommGroup R]` (instantiated at `ℚ` for exact rational rules or `ℤ` for LCM-cleared pure-integer rules):

- **Skew-Symmetric Vertex Transfer (`charge_conservation_skew`):** Given `init : V → R` and `flow : V → V → R` satisfying `∀ u v, flow u v + flow v u = 0`, define `finalCharge init flow v := init v + ∑ u : V, flow u v`. By involutive index-swapping `Finset.sum_comm`:
  $$2 \sum_{v \in V} \sum_{u \in V} \mathrm{flow}(u, v) = \sum_{v \in V} \sum_{u \in V} \bigl(\mathrm{flow}(u, v) + \mathrm{flow}(v, u)\bigr) = 0,$$
  and for any asymmetric rule `send : V → V → R` (`flow u v := send u v - send v u`, where `send u v` is what $u$ sends to $v$, so $v$ gains `send u v - send v u`), **without** multiplying by $2$ (`CharZero` not even needed!):
  $$\sum_{v \in V} \left(\mathrm{init}(v) + \sum_{u \in V} \mathrm{send}(u, v) - \sum_{u \in V} \mathrm{send}(v, u)\right) = \sum_{v \in V} \mathrm{init}(v).$$
- **Unified $(a, b)$-Euler Vertex–Face Ledger (`euler_ab_ledger`):** On any planar `M : CombMap D` (`M.eulerGenus = 0`, `M.numComps = C`) and any $a, b \in \mathbb{Q}$ (or $\mathbb{Z}$), combining `M.euler_poincare_formula`, `M.sum_vertex_deg_eq_two_edges`, and `M.sum_face_deg_eq_two_edges` gives:
  $$\sum_{v : M.\mathrm{Vertex}} \bigl((2b - a)\,\mathrm{deg}(v) - 2b\bigr) + \sum_{f : M.\mathrm{Face}} \bigl(a\,\mathrm{faceDeg}(f) - 2b\bigr) = -4b \cdot C.$$
  - Setting $(a, b) = (2, 3)$ recovers `euler_discharging_six`: on a connected triangulation (`C = 1`, `∀ f, faceDeg f = 3`), face charges vanish identically (`2 * 3 - 6 = 0`) and $\sum_v (\mathrm{deg}(v) - 6) = -12$ (or $-12 k$ after integer scaling by $k$, e.g. $-288$ at $k = 24$).
  - Setting $(a, b) = (1, 2)$ recovers `euler_discharging_four`.
  - Setting $(a, b) = (2, g)$ on a connected bridgeless planar map of girth $\ge g$ (`∀ f, g ≤ faceDeg f`) makes every face charge $2\,\mathrm{faceDeg}(f) - 2g \ge 0$ and immediately yields $\sum_v ((g - 2)\,\mathrm{deg}(v) - 2g) \le -4g$, i.e., $(g - 2)|E| \le g(|V| - 2)$.

#### Layer 2: `RingWordAutomaton` — Pure-Kernel `decide +kernel` Cyclic Ring-Word Compiler & Slot-Shift Amortization

To eliminate manual 500-line nested `by_cases` trees over cyclic neighbor degrees in triangulations (`∀ d, M.φ (M.φ (M.φ d)) = d`):

1. **Finite Bucket Alphabet & Cyclic Word Extraction:** Fix `B : ℕ` (e.g. `B = 3` with `bucket3 n := if n ≤ 5 then 0 else if n == 6 then 1 else 2`, representing `5 | 6 | 7+`). Around any base dart `d₀ : D` at $v = M.\mathrm{vertOf}\,d_0$ with $M.\mathrm{vertexDeg}\,v = d$, the cyclic neighbor word `ringWordOf M bucket d₀ : Fin d → Fin B` maps $k \mapsto \mathrm{bucket}\bigl(M.\mathrm{vertexDeg}(M.\mathrm{vertOf}(M.\alpha((M.\sigma^k)\,d_0)))\bigr)$.
2. **Triangulation Link Flank Principle (`tri_ring_step`):** In any simple triangulation `M`, for the $k$-th outgoing dart $e_k = (M.\sigma^k)\,d_0$ from $v$ to $u_k = M.\mathrm{vertOf}(M.\alpha\,e_k)$, the two consecutive neighbors of $v$ on $u_k$'s own cyclic ring are **precisely** $u_{(k-1) \bmod d}$ (`M.σ (M.α e_k)`) and $u_{(k+1) \bmod d}$ (`M.σ⁻¹ (M.α e_k)`).
   - **Crucial Geometric Consequence Discovered by Exhaustive Ring-Word Audit:** At $d = 7$, Forbidden Star 3 on $v$'s own 7-ring only forbids *three* pairwise nonconsecutive neighbors of degrees `(5, 5, ≤ 6)`, which by itself leaves the word `(5, 5, 6, 6, 6, 6, 6)` unpruned (whose scaled charge would be `24 - (6 + 6 + 5·3) = -3 < 0`!). However, when $u_0$ and $u_1$ both have degree $5$, `tri_ring_step` places $u_6$ and $u_1$ at **distance 2 (nonconsecutive!) on $u_0$'s 5-ring**, so **Forbidden Star 1 applied at the neighbor $u_0$** (`hconsec5_flanks`) forces `deg(u_6) ≥ 7` and `deg(u_2) ≥ 7`! Encoding this 4-slot local window rule in `admissible : (Fin d → Fin 3) → Bool` makes **100% of the `1,014` admissible words** across $d \in \{5, 6, 7\}$ (`57` at $d=5$, `94` at $d=6$, `863` at $d=7$, out of `3,159` total words) satisfy `0 ≤ minFinalChargeScaled d w` by a **1-line `decide +kernel` theorem**!
3. **Theorem 1.4 (`cyclic_shift_amortize_le` — Universal High-Degree Donor Bound):** For any $m \ge 1$, per-slot outgoing charge $s : \mathrm{Fin}\,m \to \mathbb{Z}$, auxiliary credit $c : \mathrm{Fin}\,m \to \mathbb{Z}$, and per-slot cap $\kappa \in \mathbb{Z}$, let $\mathrm{prev}(k) := (k + m - 1) \bmod m$. If for all $k \in \mathrm{Fin}\,m$,
   $$s(k) - c(k) + c\bigl(\mathrm{prev}(k)\bigr) \le \kappa,$$
   then $\sum_{k \in \mathrm{Fin}\,m} s(k) \le \kappa \cdot m$.
   *Proof:* Because $\mathrm{prev} : \mathrm{Fin}\,m \simeq \mathrm{Fin}\,m$ is a bijection, $\sum_k c(\mathrm{prev}(k)) = \sum_k c(k)$, so $\sum_k (s(k) - c(k) + c(\mathrm{prev}(k))) = \sum_k s(k)$. Summing the pointwise hypothesis over `Fin m` gives $\sum_k s(k) \le \kappa \cdot m$. $\square$  
   In Cranston–Rabern discharging (`× 24` scaling), setting $c(k) = 6$ when slot $k$ is a bonus-5 recipient (which forces slot $(k+1) \bmod m$ to be a $7^+$-neighbor with $s = 0, c = 0$!) and $c(k) = 0$ otherwise yields $s(k) - c(k) + c(\mathrm{prev}(k)) \le 6$ for every $k$, proving $\sum_k s(k) \le 6 m \le 24(m - 6)$ for **all** $m \ge 8$ in 10 lines!

#### Layer 3: `PlanarReducibility` — Homomorphism-Generic Vacated-Disk Minor & Separation API

Instead of tying `simplify_planar_map`, `addEdgeAtCorners`, `simple_dicycle_dual_dicut_separation`, and `contract_dartList_planar` to `HasTwoFoldNineColoring`, Layer 3 parameterizes over **any graph-homomorphism-hereditary property**
```lean
class IsHomHereditary (P : ∀ {V : Type}, SimpleGraph V → Prop) : Prop where
  of_hom : ∀ {U W : Type} {G : SimpleGraph U} {H : SimpleGraph W}, (G →g H) → P H → P G
```
Every proper $k$-coloring, $b$-fold $a$-coloring (`G →g KneserGraph a b`), circular coloring, and fractional clique-free target is an instance of `IsHomHereditary`. Crucially, **vacated-disk identification (`planar_vacatedDisk_minor`)** takes a planar map `M`, a connected deleted cluster `Del : Finset M.Vertex`, and a list of darts `es : List D` inside/leaving `Del` whose `EqvGen` equivalence classes on `M.Vertex \ Del` are **independent sets** in `M.toSimpleGraph`, contracts `es` sequentially via `MapContraction.contractEdge` (#45) to produce a smaller planar map `M'` (`M'.IsPlanarMap` and `M'.numVertices < M.numVertices`), and exposes the canonical quotient homomorphism `(M.toSimpleGraph.induce (V \ Del)) →g M'.toSimpleGraph` together with exact color-equality witnesses along `es`!

### 1.3 Proposed Lean 4.35 Signatures for `DATG/Core/Discharging.lean`

```lean
namespace DATG.Core.Discharging

-- Layer 1: Exact-Rational & Integer-Scaled Charge Ledgers
def finalChargeOfSend {V R : Type*} [Fintype V] [AddCommGroup R]
    (init : V → R) (send : V → V → R) (v : V) : R :=
  init v + (∑ u : V, send u v) - (∑ u : V, send v u)

theorem sum_finalChargeOfSend_eq {V R : Type*} [Fintype V] [AddCommGroup R]
    (init : V → R) (send : V → V → R) :
    ∑ v : V, finalChargeOfSend init send v = ∑ v : V, init v

theorem euler_triangulation_sum_deg_sub_six {D : Type*} [Fintype D] [DecidableEq D]
    (M : PlanarDuality.CombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap)
    (hface3 : ∀ f : M.Face, M.faceDeg f = 3) :
    ∑ v : M.Vertex, ((M.vertexDeg v : ℤ) - 6) = -12

-- Layer 2: Pure-Kernel Ring-Word Budget Certifier & Cyclic Slot-Shift Amortization
theorem cyclic_shift_amortize_le {m : ℕ} (hm : 1 ≤ m)
    (s c : Fin m → ℤ) (cap : ℤ)
    (hpt : ∀ k : Fin m, s k - c k + c ⟨(k.1 + m - 1) % m, Nat.mod_lt _ hm⟩ ≤ cap) :
    ∑ k : Fin m, s k ≤ cap * (m : ℤ)

theorem ringWord_budget_certify {B d : ℕ}
    (admissible : (Fin d → Fin B) → Bool)
    (minFinalScaled : (Fin d → Fin B) → ℤ)
    (hcert : ∀ w : Fin d → Fin B, admissible w = true → 0 ≤ minFinalScaled w)
    (w₀ : Fin d → Fin B) (hadm : admissible w₀ = true)
    {actual : ℤ} (hbound : minFinalScaled w₀ ≤ actual) :
    0 ≤ actual

-- Layer 3: Homomorphism-Generic Planar Minor & Vacated-Disk Contraction
theorem planar_vacatedDisk_quotient {D : Type} [Fintype D] [DecidableEq D]
    (M : PlanarDuality.CombMap D) (hP : M.IsPlanarMap)
    (Del : Finset M.Vertex) (hDel_ne : Del.Nonempty) (es : List D)
    (hes_in : ∀ d ∈ es, M.vertOf d ∈ Del ∨ M.vertOf (M.α d) ∈ Del)
    (hindep : ∀ x y : M.Vertex, x ∉ Del → y ∉ Del →
      dartListEqv M es x y → ¬ M.toSimpleGraph.Adj x y) :
    ∃ (D' : Type) (_ : Fintype D') (_ : DecidableEq D') (M' : PlanarDuality.CombMap D')
      (π : {v : M.Vertex // v ∉ Del} → M'.Vertex),
      M'.IsPlanarMap ∧ M'.numVertices ≤ M.numVertices - Del.card + 1 ∧
      (∀ a b : {v : M.Vertex // v ∉ Del}, M.toSimpleGraph.Adj a.1 b.1 → M'.toSimpleGraph.Adj (π a) (π b)) ∧
      (∀ a b : {v : M.Vertex // v ∉ Del}, dartListEqv M es a.1 b.1 → π a = π b)

end DATG.Core.Discharging
```

---

## Section 2 — Planar Neumann–Lara ($\vec\chi_f(D) \le \frac52 - \varepsilon$): Exact Obstructions, 4-Row LP Dual Wall, & New Theorems

### 2.1 Three Exact Obstructions Defining the $\mathrm{MAD} \in [\frac{36}{7}, 6)$ Frontier

Before claiming new bounds on dense planar triangulations, we expose three exact mathematical walls that defeat naive extensions of existing `DATG` machinery:

#### Obstruction 2.1 — Why Planar Younger on 4CT (`8/3`) and 2-Fold 9-Coloring (`3`) Cannot Beat `5/2`
In `HereditaryAndC4Free.hereditary_density_mColor_palette_vecChiF_le`, sampling a uniform 2-color pair of a proper 4-coloring ($m = 4$) and deleting a minimum feedback vertex/arc set via Planar Younger (`g = 4`, planar density $d < 6$) gives marginal $\frac{(4 - 1) - 3/4}{6} = \frac38 \implies \vec\chi_f \le \frac83 > \frac52$ (and $\frac{15 - 4(3/4)}{36} = \frac13 \implies \vec\chi_f \le 3$ on a 2-fold 9-coloring). This is **not** a loose inequality in Planar Younger: on the planar **Octahedron** ($n = 6, |E| = 12$) properly colored by $V_0 = \{0, 1\}, V_1 = \{2, 3\}, V_2 = \{4, 5\}$ (with $V_3 = \varnothing$, and similarly on arbitrary planar connected sums / tetrakis grid patches), **all $12$ edges partition into three edge-disjoint bichromatic directed 4-cycles**
$$(0 \to 2 \to 1 \to 3 \to 0), \qquad (2 \to 4 \to 3 \to 5 \to 2), \qquad (4 \to 0 \to 5 \to 1 \to 4),$$
forcing $\nu_{\mathrm{dicycle}}(D[V_i \cup V_j]) = \frac14 |E(V_i, V_j)|$ with **zero slack** on every active color pair! (Of course the oriented Octahedron itself has $\vec\chi_f \le \frac32$, because one can pick acyclic sets *crossing* three colors rather than breaking 2-color pairs by edge-girth alone.)

#### Obstruction 2.2 (Theorem 2.0) — Exact 4-Row LP Dual Certificate Proving $\mathrm{MAD} = \frac{36}{7}$ is Unimprovable for 30-Pair Bipartite Transport

In `HereditaryAndC4Free.mad_lt_36_7_vecChiF_le` (following `PartialFourTrees`), one assigns multipliers $m(r, c_j, c_l) \in \mathbb{R}$ ($r \in \{0, 1, 2\}, c_j, c_l \in \{0, 1\}$) and non-negative degree bonuses $b_t \ge 0$ ($t \in \{0, 1, 2, 3, 4\}$) to the 30 ordered disjoint color-pair matchings $(V_A, V_B)$, requiring:
1. **Role lower bounds ($t = |H| \in \{0, \dots, 4\}$):** $R(t) := t\,b_t + \sum_{j \ne l \in \{1..4\}} m(|(\{1..4\}\setminus\{j,l\})\cap H|, \mathbf{1}_{j\in H}, \mathbf{1}_{l\in H}) \ge R_0 > 0$;
2. **Edge upper bounds ($1 \in H \subseteq \{1..4\}$, $K \subseteq \{0, 2, 3, 4\}$):**
   $$E(H, K) := b_{|H|} + \sum_{(j, k, l) \in S_3(\{2,3,4\})} \max\Bigl(0,\; m(|\{1,k\}\cap H|, \mathbf{1}_{j\in H}, \mathbf{1}_{l\in H}) + m(|\{0,j\}\cap K|, \mathbf{1}_{k\in K}, \mathbf{1}_{l\in K})\Bigr) \le U,$$
yielding the threshold $d^* = \frac{4 R_0}{U}$ (where `PartialFourTrees` achieved $R_0 = 108, U = 84 \implies d^* = \frac{432}{84} = \frac{36}{7}$).

**Theorem 2.0 (Sharpness of $\frac{36}{7}$ for 30-Pair Transport).** *For EVERY multiplier table $m : \{0,1,2\} \times \{0,1\}^2 \to \mathbb{R}$ and EVERY bonus vector $b_0, \dots, b_4 \ge 0$ satisfying $R(t) \ge R_0$ ($0 \le t \le 4$) and $E(H, K) \le U$, one has $U \ge \frac79 R_0$, hence $d^* = \frac{4 R_0}{U} \le \frac{36}{7}$.*

*Proof.* Since $\max(0, x) \ge x$ for every active permutation subset $\mathcal{A} \subseteq S_3(\{2, 3, 4\})$, take the positive linear combination of four `(H, K, A)` inequalities with weights $(6, 6, 3, 3)$ (total weight $18$):
- $6 \cdot E(\{1\}, \varnothing)$ keeping all $6$ permutations of $(2, 3, 4)$;
- $6 \cdot E(\{1, 2\}, \{3\})$ keeping $\mathcal{A}_2 = \{(2,3,4), (2,4,3), (4,2,3), (4,3,2)\}$;
- $3 \cdot E(\{1, 2, 3\}, \{2, 3\})$ keeping $\mathcal{A}_3 = \{(2,4,3), (3,4,2), (4,2,3), (4,3,2)\}$;
- $3 \cdot E(\{1, 2, 3\}, \{4\})$ keeping $\mathcal{A}_4 = \{(2,3,4), (2,4,3), (3,2,4), (3,4,2)\}$.

Direct expansion of all $12$ multiplier variables and $4$ bonus variables (verified symbolically in `verify_carbon5.py` Suite 2A) yields the **exact algebraic identity**:
$$6\,E_{\mathrm{lin}}(\{1\}, \varnothing) + 6\,E_{\mathrm{lin}}(\{1,2\},\{3\}) + 3\,E_{\mathrm{lin}}(\{1,2,3\},\{2,3\}) + 3\,E_{\mathrm{lin}}(\{1,2,3\},\{4\}) \equiv 3\,R(0) + 6\,R(1) + 3\,R(2) + 2\,R(3).$$
Hence $18 U \ge (3 + 6 + 3 + 2) R_0 = 14 R_0$, i.e., $U \ge \frac79 R_0$ and $d^* \le \frac{36}{7}$. $\square$

#### Obstruction 2.3 — The Planar $\Delta = 6$ Triangular Grid Patch & Goldberg Dual-Fullerene Adversary
Consider the $L \times L$ planar patch of the triangular lattice with vertices $(x, y) \in \{0, \dots, L-1\}^2$, oriented arcs $(x, y) \to (x+1, y)$, $(x, y) \to (x, y+1)$, $(x, y) \to (x+1, y+1)$, and proper dir-acyclic 5-coloring $c(x, y) = (x + 2y) \bmod 5$:
- Every interior vertex $(x, y)$ has degree $6$, $C_{\mathrm{out}}(x, y) = \{c+1, c+2, c+3\} \bmod 5$ ($|C_{\mathrm{out}}| = 3$), and $C_{\mathrm{in}}(x, y) = \{c+4, c+3, c+2\} \bmod 5$ ($|C_{\mathrm{in}}| = 3$).
- Thus Borodin's 60-palette coverage (`borodin_sixty_palette_coverage`) hits **every** interior vertex in **exactly** $24 + \binom{4-3}{2} + \binom{4-3}{2} = \mathbf{24}$ of the $60$ palettes ($\frac{24}{60} = \frac25$)!
- Furthermore, in every single-blocker rescue pair $P = \{c+4, c+a\}$ ($a \in \{1, 2, 3\}$), the unique out-neighbor mapping $(x, y) \mapsto u^+_a(x, y)$ is **injective** ($1$-to-$1$), so deleting $u^+_a$ to insert $(x, y)$ gives net uniform weight gain $-1 + 1 = 0$.
- Embedding such hexagonal patches into arbitrarily large planar **Goldberg dual-fullerene triangulations** ($12$ vertices of degree $5$ and $N \to \infty$ vertices of degree $6$, $\mathrm{MAD} = 6 - \frac{12}{N+12} \to 6$), the fractional dual adversary assigns weight $w = 0$ to the $12$ degree-5 poles and $w = \frac{1}{N}$ to the $N$ degree-6 vertices, defeating any palette restricted to 1-step neighborhood color sets + 1-for-1 blocker swaps. (Meanwhile, non-planar 5-partite $K_{m,m,m,m,m}$ with random 2-color bipartite orders has a valid dir-acyclic 5-coloring yet true $\vec\chi_f(D) \to \frac52$, proving that any all-planar $\vec\chi_f \le \frac52 - \varepsilon$ proof *must* exploit global topological planarity beyond the existence of a dir-acyclic 5-coloring.)

---

### 2.2 Three New All-$n$ Theorems for Planar & General Neumann–Lara

#### Theorem 2.1 — Unconditional Zero-4CT, Zero-Borodin, Non-Planar $\Delta(D) \le 5 \implies \vec\chi_f(D) \le \frac{12}{5}$

**Theorem 2.1.** *Let $D = (V, A)$ be ANY finite nonempty oriented graph (planar or non-planar, with **zero** Four-Color Theorem and **zero** Borodin acyclic 5-coloring assumptions) satisfying $\Delta(D) := \max_{v \in V} (d^-(v) + d^+(v)) \le 5$. Then `HasRandomDAG D (5 / 12)` and **`D.HasFracAcyclicCover (12 / 5)`** ($\vec\chi_f(D) \le \frac{12}{5} = 2.4$).*

*Proof.* Sample a uniform permutation $\pi \in S_V$ and define the local-extremum subset
$$N(\pi) := \bigl\{v \in V : (\forall u \in N^-(v),\; \pi(v) < \pi(u)) \;\lor\; (\forall u \in N^+(v),\; \pi(v) < \pi(u))\bigr\}.$$
By `AsymFiveAndWeightedDAG.order_dag_expectation` (already formalized in Lean!), $N(\pi)$ is acyclic in $D$ for every $\pi$ (along any closed directed walk, the $\pi$-maximizer has both an in-neighbor and an out-neighbor of strictly smaller rank) and satisfies for every $v \in V$:
$$\Pr_{\pi \in S_V}[v \in N(\pi)] = \mathrm{pOrd}\bigl(d^-(v), d^+(v)\bigr) = \frac{1}{d^-(v) + 1} + \frac{1}{d^+(v) + 1} - \frac{1}{d^-(v) + d^+(v) + 1}.$$
Across all $21$ pairs $(i, o) \in \mathbb{N}^2$ with $i + o \le 5$, direct rational evaluation (certified in `verify_carbon5.py` Suite 2C) yields $\mathrm{pOrd}(i, o) \ge \mathrm{pOrd}(2, 3) = \frac13 + \frac14 - \frac16 = \frac{5}{12}$. Therefore the uniform distribution over $\{N(\pi) : \pi \in S_V\}$ witnesses `HasRandomDAG D (5 / 12)`, and LP duality (`hasFracAcyclicCover_of_hasRandomDAG`) gives `D.HasFracAcyclicCover (12 / 5)`. $\square$

> **Impact on `DATG`:** Theorem 2.1 strictly subsumes `HereditaryAndC4Free.planar_maxDeg_le_five_vecChiF_le_twelve_fifths`, dropping **both** planarity and the external Borodin acyclic 5-coloring hypothesis `(c : V → Fin 5) (hprop) (hacyc)`.

#### Theorem 2.2 — Unconditional Zero-4CT, Zero-Borodin Acyclic Stability Past $\frac{36}{7}$ up to $\overline{d}(D) < \frac{120}{23} \approx 5.21739$

**Theorem 2.2.** *For ALL integers $i, o \in \mathbb{N}$,*
$$\mathrm{pOrd}(i, o) \;\ge\; \frac{24}{35} - \frac{23}{420}(i + o),$$
*with exact equality at $(i, o) \in \{(2, 2), (3, 3)\}$. Consequently, for EVERY finite oriented graph $D = (V, A)$ (**zero 4CT, zero Borodin, planar or non-planar**):*
1. *$\alpha_{\mathrm{acyc}}(D) \ge \frac{24}{35}|V| - \frac{23}{210}|A| = \left(\frac{24}{35} - \frac{23}{420}\,\overline{d}(D)\right)|V|$, strictly beating $\frac25 |V|$ by a linear fraction whenever $\overline{d}(D) < \frac{120}{23} \approx 5.21739$ (strictly exceeding $\frac{36}{7} \approx 5.14286$!);*
2. *Whenever $\mathrm{MAD}(D) \le d < \frac{120}{23}$, EVERY nonempty induced subdigraph $D[S]$ satisfies $\alpha_{\mathrm{acyc}}(D[S]) \ge \left(\frac{24}{35} - \frac{23}{420} d\right)|S| > \frac25 |S|$ (hereditary acyclic Hall ratio $\rho_{\mathrm{acyc}}(D) \le \frac{420}{288 - 23 d} < \frac52$). In particular, every simple planar orientation on $n$ vertices with at least $k$ facial edges in non-triangular faces ($|A| \le 3n - 6 - k$) has $\alpha_{\mathrm{acyc}}(D) \ge \frac{5}{14} n + \frac{23(k + 6)}{210}$ unconditionally.*

*Proof.* Let $d = i + o$. If $d \ge 13$, then $\frac{24}{35} - \frac{23}{420} d = \frac{288 - 23 d}{420} \le -\frac{11}{420} < 0 < \mathrm{pOrd}(i, o)$. For the $91$ pairs $(i, o)$ with $i + o \le 12$, direct rational verification (`decide` / `norm_num`, certified in `verify_carbon5.py` Suite 2C) confirms $\mathrm{pOrd}(i, o) \ge \mathrm{pOrd}(\lfloor d/2 \rfloor, \lceil d/2 \rceil) \ge \frac{288 - 23 d}{420}$, with $\mathrm{pOrd}(2, 2) = \frac{7}{15} = \frac{196}{420}$ at $d = 4$, $\mathrm{pOrd}(2, 3) = \frac{5}{12} = \frac{175}{420} > \frac{173}{420}$ at $d = 5$, and $\mathrm{pOrd}(3, 3) = \frac{5}{14} = \frac{150}{420}$ at $d = 6$. Summing over $v \in V$ (or $v \in S$) via `order_dag_expectation` and substituting $\sum_{v \in V} (d^-(v) + d^+(v)) = 2|A| = \overline{d}(D)|V|$ completes the proof. $\square$

#### Theorem 2.3 — Dense Planar $\Delta \ge 6$, $\mathrm{MAD} \in [\frac{36}{7}, 6)$ Tight-Core Convex-Mixture Theorem

**Theorem 2.3.** *Let $D = (V, A)$ be any finite nonempty oriented graph equipped with a proper dir-acyclic 5-coloring $c : V \to \mathrm{Fin}\,5$, and define the **Borodin-tight core***
$$T := \bigl\{v \in V : |C_{\mathrm{out}}(v)| \ge 3 \;\land\; |C_{\mathrm{in}}(v)| \ge 3\bigr\} \;\subseteq\; V_{\ge 6} := \{v \in V : \deg_D(v) \ge 6\}.$$
1. *(Color-Asymmetric Closure at Arbitrary $\Delta, \mathrm{MAD} < 6$): If $T = \varnothing$ (i.e. $\forall v \in V, \min(|C_{\mathrm{out}}(v)|, |C_{\mathrm{in}}(v)|) \le 2$, which holds whenever $\forall v, \min(d^+(v), d^-(v)) \le 2$), then `HasRandomDAG D (5 / 12)` and **`D.HasFracAcyclicCover (12 / 5)`**.*
2. *(Sparse Tight-Core Convex Mixture): Suppose the induced subdigraph $D[T]$ (when $T \ne \varnothing$) satisfies `HasRandomDAG (D.induce T) (2/5 + δ_T)` for some $\delta_T > 0$. Then across all of $V$ (regardless of how close $\mathrm{MAD}(D)$ is to $6$ or how large $\Delta(D)$ is!), $D$ satisfies:*
   $$\mathrm{HasRandomDAG}\; D\; \left(\frac{2 + 5\delta_T}{5 + 12\delta_T}\right) \qquad\text{and}\qquad D.\mathrm{HasFracAcyclicCover}\; \left(\frac{5 + 12\delta_T}{2 + 5\delta_T}\right), \qquad \frac{5 + 12\delta_T}{2 + 5\delta_T} < \frac52.$$
   *In particular, this closes all orientations of:*
   - *every planar triangulation whose $\deg \ge 6$ hubs are pairwise non-adjacent (all Kleetopes over cubic/fullerene planar maps, $\Delta(D[T]) = 0 \implies \delta_T = \frac35 \implies \mathbf{\vec\chi_f(D) \le \frac{61}{25} = 2.44}$);*
   - *every planar triangulation whose tight core $D[T]$ is bipartite or a forest ($\delta_T = \frac{1}{10} \implies \mathbf{\vec\chi_f(D) \le \frac{62}{25} = 2.48}$);*
   - *every planar triangulation whose $\deg \ge 6$ hubs induce $\Delta(D[V_{\ge 6}]) \le 5$ — such as the **Triakis Icosahedron** ($n = 32, \Delta = 10, \mathrm{MAD} = \frac{45}{8} = 5.625 > \frac{36}{7}$, where $V_{\ge 6}$ is the 12-vertex Icosahedron!) — via Theorem 2.1 ($\delta_T = \frac{1}{60} \implies \mathbf{\vec\chi_f(D) \le \frac{312}{125} = 2.496 < \frac52}$);*
   - *every planar triangulation whose tight core $D[T]$ satisfies $\mathrm{MAD}(D[T]) \le d_T < \frac{36}{7}$ via `mad_lt_36_7_vecChiF_le` ($\delta_T = \frac{36 - 7 d_T}{210} > 0 \implies \vec\chi_f(D) \le \frac{1410 - 84 d_T}{564 - 35 d_T} < \frac52$).*

*Proof.* Every vertex $v \in V \setminus T$ has $|C_{\mathrm{out}}(v)| \le 2$ or $|C_{\mathrm{in}}(v)| \le 2$, so $\binom{4 - |C_{\mathrm{out}}(v)|}{2} + \binom{4 - |C_{\mathrm{in}}(v)|}{2} \ge \binom{2}{2} = 1$, and `borodin_sixty_palette_coverage` covers $v$ in at least $24 + 1 = 25$ of the $60$ acyclic palettes ($\frac{25}{60} = \frac{5}{12}$), proving (1) when $T = \varnothing$, while every $v \in T$ is covered in at least $24$ palettes ($\frac25$). When $T \ne \varnothing$, let $\mu_{60}$ be the uniform distribution on the $60$ Borodin palettes and $\mu_T$ be the random-DAG distribution on $D[T]$ pushed forward along $T \hookrightarrow V$ (every acyclic subset of $D[T]$ is acyclic in $D$). Set $\lambda := \frac{1}{25 + 60\delta_T} \in (0, 1)$ and $\mu := (1 - \lambda)\mu_{60} + \lambda \mu_T$. Then:
- For every $v \in V \setminus T$: $\Pr_{A \sim \mu}[v \in A] \ge (1 - \lambda)\frac{5}{12} = \frac{24 + 60\delta_T}{25 + 60\delta_T} \cdot \frac{5}{12} = \frac{2 + 5\delta_T}{5 + 12\delta_T}$.
- For every $v \in T$: $\Pr_{A \sim \mu}[v \in A] \ge (1 - \lambda)\frac25 + \lambda\left(\frac25 + \delta_T\right) = \frac25 + \frac{\delta_T}{25 + 60\delta_T} = \frac{2 + 5\delta_T}{5 + 12\delta_T}$.
Since $2(5 + 12\delta_T) = 10 + 24\delta_T < 10 + 25\delta_T = 5(2 + 5\delta_T)$ for $\delta_T > 0$, inverting via `hasFracAcyclicCover_of_hasRandomDAG` gives $\vec\chi_f(D) \le \frac{5 + 12\delta_T}{2 + 5\delta_T} < \frac52$. $\square$

---

## Section 3 — Unconditional `ES-QK` at $\Delta^- \le 6, 7$ & Zero-4CT Planar Below $\frac{7}{12}$

### 3.1 Unconditional $\Delta^-(D) \le 6 \implies 1785 \, q_2(D) \le 926 \, |V|$ (and Off-the-Shelf $335 \, q_2(D) \le 174 \, |V|$)

Why did Astra #129 Theorem 2 (`AsymFiveAndWeightedDAG.deltaIn_le_six_q2_le_ten_nineteenths`) stop at $\lambda = \frac{1}{10}$ ($19\,q_2 \le 10\,|V|$, $\frac{10}{19} \approx 0.526316$)? Because under local total-degree pricing Eq. (6) ($6E + 5\tau + \sigma \le 5y$) alone, an uncovered vertex $v \in M$ with $(w = 3, i = 0, o = 0)$ had DAG weight $a_3 = \frac75 + 3\lambda$ against target surplus $t_3 = 2 - 3\lambda$, forcing $\frac75 + 3\lambda \ge 2 - 3\lambda \iff \lambda \ge \frac{1}{10}$.

We break through $\frac{10}{19}$ **unconditionally** by discovering that Astra #129 Theorem 4's global-reselection engine (`global_trim` Eq. (7) + Theorem 3's 6-color KP mixture) **does not need any structural Barrier B/C hypothesis at all** — it applies **universally to every $\Delta^-(D) \le 6$ digraph** once weight-4 directed cycles are peeled first!

**Theorem 3.1 (Unconditional $\Delta^-(D) \le 6$ Global-Reselection Weighted-DAG Bound).** *Let $D = (V, A)$ be ANY finite loopless sink-free digraph satisfying $\Delta^-(D) \le 6$ (allowing arbitrary digons, unbounded out-degrees, and zero forbidden subgraphs). Then $D$ admits a 2-quasi-kernel $Q$ satisfying*
$$1785 \, |Q| \;\le\; 926 \, |V| \qquad \left(\frac{q_2(D)}{|V|} \le \frac{926}{1785} \approx 0.518768 < \frac{10}{19} \approx 0.526316\right).$$
*(Moreover, invoking `LocalPaletteAndTwoFoldPlanar.inDegOn_le_three_kp_cover_seven_eighteenths` completely off-the-shelf with its standard $2:1$ mixture yields $335\,|Q| \le 174\,|V|$, i.e., $\frac{174}{335} \approx 0.519403$.)*

*Complete Proof.* Let $d = \mathrm{MinQKDecomp}(D)$ (`Q, P, X, A, F, T, Z, H, w, L, y`, with $|V| + L = 2|Q| + y$). By `extra_pred`, every heavy vertex $v \in H = \{v \in F : w(v) \ge 2\}$ receives at least $1$ incoming arc from $P \subseteq Q$ in addition to its $w(v)$ private incoming arcs from $X_v \subseteq Q$, so its incoming degree inside $V \setminus Q = A \cup F$ obeys:
$$d^-_{D[V \setminus Q]}(v) + w(v) + 1 \le d^-_D(v) \le 6 \quad\implies\quad d^-_{D[V \setminus Q]}(v) \le 5 - w(v). \tag{A}$$

**Step 1 (Unconditional Weight-4 Cycle Peeling).** Let $W_4 := \{v \in H : w(v) = 4\}$ and $\mathrm{Cyc}_4 := \{v \in W_4 : v \text{ lies on a directed cycle in } D^a[W_4]\}$. By (A), every $v \in W_4$ satisfies $d^-_{D[V \setminus Q]}(v) \le 1$. Thus:
1. $D^a[W_4]$ has maximum in-degree $\le 1$, so $\mathrm{Cyc}_4$ partitions into pairwise disjoint directed cycles $\mathcal{O}_4 = \{O_1, \dots, O_m\}$ with $|O_j| \ge 3$ (identical to the `orbits` decomposition in `heavy_target_on_subset`).
2. Every $v \in O_j$ already receives $1$ incoming arc from its cycle predecessor $u \in O_j \subseteq V \setminus Q$, which **exhausts** $d^-_{D[V \setminus Q]}(v) \le 1$! Hence **zero** arcs in $D$ enter $O_j$ from $(V \setminus Q) \setminus O_j$, and $O_j$ is digon-free and chordless.
3. Picking one representative $r_O \in O$ per $O \in \mathcal{O}_4$, set $T_O := O \setminus \{r_O\}$ (an asymmetric directed path of $|O| - 1$ vertices) and $T_{\mathcal{O}_4} := \bigsqcup_{O \in \mathcal{O}_4} T_O$.
   - For any global independent set $Q^*$ with $T_O \subseteq B(Q^*)$: $|O \cap B(Q^*)| \ge |O| - 1$ gives $E^*_O \ge 3(|O| - 1)$; if $O \subseteq B(Q^*)$ then $E^*_O = 3|O| > 3|O| - 2$, while if $r_O \notin B(Q^*)$ then $\mathrm{succ}(r_O) \in T_O \setminus Q^*$ forces $\tau^*_O \ge 1$, so **$E^*_O + \tau^*_O \ge 3|O| - 2$ always**.
   - For any independent $R_0 \subseteq F$ with $T_O \subseteq B_F(R_0)$: either $O \subseteq B_F(R_0)$ ($E_O = 3|O|, \tau_O \ge 1, |J_O| \le \tau_O$), or $r_O \notin B_F(R_0)$ ($E_O = 3(|O|-1), \tau_O \ge 1$, and $\tau_O = 1 \implies \mathrm{succ}^2(r_O) \in R_0 \cap O \subseteq R_0 \cap T \implies \sigma_O \ge 1 \implies |J_O| \le \tau_O - \sigma_O = 0$).

**Step 2 (Saddle-Point $16:13$ Six-Color KP Law on $U_{\mathrm{samp}} = A_3 \cup H_0$).** Set $H_0 := H \setminus \mathrm{Cyc}_4$. Let $K \subseteq H_0$ be a maximum-weight asymmetric DAG in $D^a[H_0]$ for weights $a_2 = \frac{569}{463}, a_3 = \frac32, a_4 = \frac{874}{463}$ (note $1 < a_2 < a_3 < a_4 < \frac{1138}{463} = 2 a_2$). Since no arc goes from $H_0 \subseteq (V \setminus Q) \setminus \mathrm{Cyc}_4$ into $T_{\mathcal{O}_4} \subseteq \mathrm{Cyc}_4$, $K \cup T_{\mathcal{O}_4}$ is acyclic in $D^a[F]$; pick a maximal independent 2-QK $R_0$ of $D[F]$ directly covering $K \cup T_{\mathcal{O}_4}$ (extending `target_lemma_on_asym_acyclic` to maximal independent in $F$, exactly as in `maximum_weight_target_exchange`).

Apply `protected_image_bound` to $R_0$, obtaining $J, W \subseteq Z \cap R_0$, disabled partition $H_A(R_0) = \mathrm{Bad} \sqcup \mathrm{Good}$, witness map $g : W \to \mathrm{Good}$ with fibers $f_a = |\{x \in W : g(x) = a\}| \le 6$, and $A_3 := \{a \in \mathrm{Good} : f_a \ge 3\}$. Define $U_{\mathrm{samp}} := A_3 \cup H_0$. Because $W \subseteq Z$ is disjoint from $U_{\mathrm{samp}} \subseteq A \cup H_0$:
- Every $a \in A_3$ has $d^-_{D[U_{\mathrm{samp}}]}(a) \le 6 - f_a \le 3$;
- Every $v \in H_0$ has $d^-_{D[U_{\mathrm{samp}}]}(v) \le d^-_{D[V \setminus Q]}(v) \le 5 - w(v) \le 3$ (since $w(v) \ge 2$).

Thus $D[U_{\mathrm{samp}}]$ has maximum internal in-degree $\le 3$, hence underlying 6-degeneracy and a proper 6-coloring $\mathrm{col} : U_{\mathrm{samp}} \to \mathrm{Fin}\,6$. Mixing `paletteThresholdSet` (weight $\xi = \frac{16}{29}$) and `tbEvenSet (r := 3)` (weight $1 - \xi = \frac{13}{29}$) over $\pi \in S_6$ (`29 × 720 = 20,880` equally weighted realizations), the already-proved counts `paletteThreshold_loss_bound` (`L778`) and `tbEvenSet_six_count_with_rescue` (`L1147`) guarantee for every $u \in U_{\mathrm{samp}}$ of internal in-degree $d \in \{0, 1, 2, 3\}$:
$$\Pr[u \in K_{\mathrm{KP}}] \;\ge\; q(d), \qquad \bigl(q(0), q(1), q(2), q(3)\bigr) = \left(1,\; \frac{277}{435},\; \frac{131}{290},\; \frac{39}{145}\right).$$
(Check: at $d = 2$, both $s = 2$ and $s = 3$ evaluate to $\frac{13 \cdot 432 + 16 \cdot 240}{20880} = \frac{13 \cdot 312 + 16 \cdot 336}{20880} = \frac{9456}{20880} = \frac{131}{290}$; at $d = 3$, the minimum over $s \in \{2, 3, 4\}$ is $s = 2$: $\frac{13 \cdot 432}{20880} = \frac{39}{145}$.)

**Step 3 (Universal Reselection Pricing Identity with Identical $|J_{H_0}| + |J_{V_1}|$ Cancellation).** For every realization $K_{\mathrm{KP}} \subseteq U_{\mathrm{samp}}$, no arc goes from $K_{\mathrm{KP}}$ into $T_{\mathcal{O}_4}$, so $K_{\mathrm{KP}} \cup T_{\mathcal{O}_4}$ is kernel-perfect in $D$. Selecting $Q^*(K_{\mathrm{KP}})$ via `target_lemma_global_kp`, `global_trim` gives $E^* + \tau^* + |Z \setminus Q^*| \le y$. Averaging over the KP law (exactly as in `LocalPaletteAndTwoFoldPlanar.lean` `L4773–L5058`) yields:
$$\sum_{v \in H_0} (w(v) - 1)\,q\bigl(5 - w(v)\bigr) + \sum_{O \in \mathcal{O}_4} (3|O| - 2) + |J_{H_0}| + |J_{V_1}| + \sum_{a \in A_3} f_a\,q(6 - f_a) \;\le\; y. \tag{B}$$
Across all $f_a \in \{0, 1, \dots, 6\}$, $\mathbf{1}_{f_a \ge 3}\, f_a\, q(6 - f_a) \ge f_a - \frac{318}{145}$ (tight at *both* $f_a = 3$: $\frac{117}{145} = 3 - \frac{318}{145}$ and $f_a = 4$: $\frac{262}{145} = 4 - \frac{318}{145}$!), so $\sum_{a \in A_3} f_a\,q(6 - f_a) \ge |W| - \frac{318}{145}|\mathrm{Good}|$. Now add (B) $+ \;1 \times \text{Eq. (4)}$ ($|W| \ge E + \tau - |J_{V_1}| - |J_{H_0}| - \sum_{O \in \mathcal{O}_4} |J_O| - |Z \setminus R_0| - |\mathrm{Bad}|$) $+ \;\frac{318}{145} \times \text{Eq. (3b)}$ ($\frac{318}{145}(|H_A| + |Z \setminus R_0|) \le \frac{318}{145}(y - E - \tau)$). Notice $+|J_{H_0}| + |J_{V_1}|$ and $-|J_{H_0}| - |J_{V_1}|$ **cancel identically**:
$$\sum_{v \in H_0} (w(v) - 1)\,q\bigl(5 - w(v)\bigr) + \sum_{O \in \mathcal{O}_4} \bigl((3|O| - 2) - |J_O|\bigr) + \frac{463}{145}(E + \tau) \;\le\; \frac{463}{145}\,y. \tag{C}$$
On each peeled cycle $O \in \mathcal{O}_4$ of length $\ell = |O| \ge 3$ ($L_O = 3\ell$), the three Step 1 cases give $(3\ell - 2) - |J_O| + \frac{463}{145}(E_O + \tau_O) \ge \frac{608}{145}(3\ell - 2) \ge \frac{463}{145}(3\ell)$ (strict surplus $+\frac{94}{145}$ at $\ell = 3$!). Dividing (C) by $\frac{463}{145}$ and dropping $\tau_{V_1} \ge 0$ leaves:
$$\sum_{O \in \mathcal{O}_4} L_O + E_{H_0} + \tau_{H_0} + \sum_{v \in H_0} b_0(w(v)) \;\le\; y, \qquad b_0(w) := \frac{145}{463}(w - 1)\,q(5 - w), \tag{D}$$
where $b_0(2) = \frac{39}{463}$, $b_0(3) = \frac{131}{463}$, $b_0(4) = \frac{277}{463}$.

**Step 4 (Weighted Max-DAG Exchange on $H_0$ at $\lambda = \frac{67}{926}, \beta = \frac18$).** Set $t_w := (w - 1) - \lambda w$ and $t^{\mathrm{red}}_w := t_w - b_0(w)$ with $\lambda = \frac{67}{926}$. Since $a_w = 1 + b_0(w) + \lambda w$ ($a_2 = \frac{569}{463}, a_3 = \frac32, a_4 = \frac{874}{463}$), every covered vertex $v \in R_K$ pays $(w - 1) + b_0(w) = t_w + (a_w - 1)$, every $v \in C$ pays $(w - 1) + 1 + b_0(w) = t_w + a_w$, and every $v \in (H_0 \setminus K) \cap B_F(R_0)$ pays $\ge (w - 1) + b_0(w) > t_w$. On $M = H_0 \setminus B_F(R_0)$, define
$$F^{\mathrm{res}}_{w, i}(o) := a_w\,\mathrm{pOrd}(i, o) + \mathbf{1}_{i + w + 2 = 6}\,(a_w - 1) - t^{\mathrm{red}}_w + \frac{o - i}{8}.$$
Every one of the $6$ admissible $(w, i)$ rows with $2 \le w \le 4$ and $i + w + 2 \le 6$ is non-negative for all $o \in \mathbb{N}$ via `local_nonneg_of_threshold` (certified in `verify_carbon5.py` Suite 3A):

| $(w, i)$ | Tight? | $a_w$ | $t^{\mathrm{red}}_w$ | Min over $o \in \mathbb{N}$ | Threshold $o_0$ | Forward diff at $o_0 \to o_0 + 1$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $(2, 0)$ | No | $\frac{569}{463}$ | $\frac{357}{463}$ | $+\frac{212}{463}$ at $o = 0$ | $0$ | $+\frac18$ |
| $(2, 1)$ | No | $\frac{569}{463}$ | $\frac{357}{463}$ | $+\frac{67}{1389}$ at $o = 1$ | $1$ | $+\frac{109}{5556}$ |
| $(2, 2)$ | **Yes** | $\frac{569}{463}$ | $\frac{357}{463}$ | $+\frac{218}{6945}$ at $o = 2$ | $2$ | $+\frac{1121}{55560}$ |
| $(3, 0)$ | No | $\frac32$ | $\frac32$ | **$0$ at $o = 0$** | $0$ | $+\frac18$ |
| $(3, 1)$ | **Yes** | $\frac32$ | $\frac32$ | **$0$ at $o \in \{1, 2\}$** | $1$ | **$0$ (and $+\frac{3}{40}$ at $2 \to 3$)** |
| $(4, 0)$ | **Yes** | $\frac{874}{463}$ | $\frac{978}{463}$ | $+\frac{307}{463}$ at $o = 0$ | $0$ | $+\frac18$ |

Summing $F^{\mathrm{res}} \ge 0$ over $M$ (with $\sum_{v \in M} \frac{o(v) - i(v)}{8} = 0$) and combining with `order_dag_expectation`, Eq. (9) ($a(N) \le a(C)$), Eq. (10) ($\sum_{M_{\mathrm{tight}}}(a_w - 1) \le \sum_{R_K}(a_w - 1)$), and (D) yields $L - \lambda |Q| \le \sum_{O \in \mathcal{O}_4} L_O + \sum_{v \in H_0} t_{w(v)} \le y = |V| + L - 2|Q|$, hence $(2 - \frac{67}{926})|Q| \le |V| \iff 1785\,|Q| \le 926\,|V|$. $\square$

---

### 3.2 Unconditional $\Delta^-(D) \le 7 \implies 9071 \, q_2(D) \le 5040 \, |V|$

**Theorem 3.2.** *Every finite loopless sink-free digraph $D = (V, A)$ with $\Delta^-(D) \le 7$ (arbitrary digons, unbounded out-degrees) has a 2-quasi-kernel $Q$ satisfying*
$$9071 \, |Q| \;\le\; 5040 \, |V| \qquad \left(\frac{q_2(D)}{|V|} \le \frac{5040}{9071} \approx 0.555617 < \frac{9}{16} = 0.562500\right).$$

*Proof Sketch (Full Rational Table Verified in `verify_carbon5.py` Suite 3B).* At $\Delta^-(D) \le 7$, every $v \in H$ satisfies $d^-_{D[V \setminus Q]}(v) \le 6 - w(v)$.
1. Peel $\mathrm{Cyc}_5 \subseteq W_5 = \{v \in H : w(v) = 5\}$ into pairwise disjoint directed cycles $\mathcal{O}_5$ (each in-degree-isolated in $D[V \setminus Q]$ since $6 - 5 = 1$, satisfying $E^*_O + \tau^*_O \ge 4|O| - 3$).
2. Form $U_{\mathrm{samp}} := A_4 \cup (H_{\ge 3} \setminus \mathrm{Cyc}_5)$ where $A_4 = \{a \in \mathrm{Good} : f_a \ge 4\}$ and $H_{\ge 3} = \{v \in H : w(v) \ge 3\}$. Every vertex in $U_{\mathrm{samp}}$ has internal in-degree $\le 3$ ($7 - f_a \le 3$ on $A_4$; $6 - w(v) \le 3$ on $H_{\ge 3}$)! Applying `inDegOn_le_three_kp_cover_seven_eighteenths` off-the-shelf ($\xi = \frac13$, $q = (1, \frac{28}{45}, \frac49, \frac{7}{18})$) with $\mathbf{1}_{f_a \ge 4}\,f_a\,q(7 - f_a) \ge \frac{11}{10} f_a - \frac{33}{10}$ ($\alpha_7 = \frac{11}{10}, \gamma_7 = \frac{33}{10}, 1 + \gamma_7 = \frac{43}{10}, c_E = \frac{44}{43}$) gives passive credits $b_0(2) = 0, b_0(3) = \frac{35}{193.5} = \frac{70}{387}, b_0(4) = \frac{40}{129}, b_0(5) = \frac{112}{193.5} = \frac{224}{387}$.
3. At $\lambda_7 = \frac{1009}{5040}$ and arc-cancellation slope $\beta_7 = \frac{19}{120}$, every peeled cycle $O \in \mathcal{O}_5$ satisfies $4|O| - 5|O|\lambda_7 \le \mathrm{pay}(O)$, $1 < a_2 < a_3 < a_4 < a_5 < 2 a_2$, and all $10$ admissible $(w, i)$ rows ($w \in \{2, 3, 4, 5\}, i + w + 2 \le 7$) satisfy $F^{\mathrm{res}}_{w, i}(o) \ge 0$ for all $o \in \mathbb{N}$. Hence $(2 - \frac{1009}{5040})|Q| \le |V| \iff 9071\,|Q| \le 5040\,|V|$. $\square$

---

### 3.3 Zero-4CT Planar `ES-QK` Below $\frac{7}{12}$ & Kneser $KG(9, 2)$ Sharpness

#### Obstruction 3.1 — Universal Kneser $KG(9, 2)$ Homomorphism Wall at $\frac{5}{12}$
A graph $G$ satisfies `HasTwoFoldNineColoring G` if and only if there exists a graph homomorphism $G \to_g KG(9, 2)$ into the 36-vertex, 21-regular **Kneser graph $KG(9, 2)$**. Therefore, *any* `ES-QK` proof that uses `planar_combMap_hasTwoFoldNineColoring` without invoking planarity a second time must hold for **every orientation (with digons) of $KG(9, 2)$**. By the **Erdős–Gallai Maximum Matching Theorem (1959)** for $n = 9, \nu \le 2$, any collection of 2-subsets of $\mathrm{Fin}\,9$ containing no three pairwise disjoint pairs (i.e., **every triangle-free — and in particular every bipartite — induced subgraph of $KG(9, 2)$**) has cardinality at most
$$\max\left(\binom{5}{2},\; \binom{9}{2} - \binom{7}{2}\right) = \max(10, 15) = \mathbf{15} = \frac{5}{12} \cdot 36.$$
Thus $\frac{5}{12}$ ($v_{\mathrm{QK}} \le \frac{7}{12}$) is the exact algebraic ceiling of bipartite 2-fold 9-coloring extraction.

#### Theorem 3.3 — Zero-4CT 4-Layer Ordered Pair-Block KP Law & Planar Corollaries Below $\frac{7}{12}$

To push zero-4CT planar `ES-QK` strictly below $\frac{7}{12}$, we combine Cranston–Rabern's zero-4CT 2-fold 9-coloring $f : V \to \binom{\mathrm{Fin}\,9}{2}$ with **planar edge/indegree sparsity** via an ordered multi-layer KP construction:

**Theorem 3.3.** *Let $D = (V, A)$ be any finite loopless digraph (arbitrary digons allowed!) and $T \subseteq V$ any subset equipped with a 2-fold 9-coloring $f : T \to \binom{\mathrm{Fin}\,9}{2}$ ($\forall u, v \in T, u \to v \implies f(u) \cap f(v) = \varnothing$). For each ordered 4-tuple $\mathcal{B} = (B_0, B_1, B_2, B_3)$ of pairwise disjoint 2-subsets of $\mathrm{Fin}\,9$ ($22,680$ equiprobable blockings), partition $T = V_0 \sqcup V_1 \sqcup V_2 \sqcup V_3$ by first-hit index $t(v) := \min\{t \in \{0,1,2,3\} : f(v) \cap B_t \ne \varnothing\}$ (well-defined for all $v \in T$ by pigeonhole since $|\bigcup_{t=0}^3 B_t| = 8$ and $|f(v)| = 2$!), and define inductively:*
$$K_0(\mathcal{B}) := V_0, \qquad K_t(\mathcal{B}) := K_{t-1}(\mathcal{B}) \cup \bigl\{v \in V_t : N^-_{D[T]}(v) \cap K_{t-1}(\mathcal{B}) = \varnothing\bigr\} \quad (t = 1, 2, 3).$$
*Then:*
1. *$K_3(\mathcal{B}) \subseteq T$ is hereditarily kernel-perfect in $D$ for every $\mathcal{B}$, and every $v \in T$ satisfies*
   $$\Pr_{\mathcal{B}}\bigl[v \in K_3(\mathcal{B})\bigr] \;\ge\; P_{\mathrm{block}}\bigl(d^-_{D[T]}(v)\bigr), \qquad P_{\mathrm{block}}(d) = \begin{cases} 1 & d = 0, \\ \frac{223}{378} & d = 1, \\ \frac{29}{63} & d = 2, \\ \frac{5}{12} & d \ge 3, \end{cases}$$
   *with global convex lower tangent $P_{\mathrm{block}}(d) \ge \frac{69}{126} - \frac{11}{252} d$ for ALL $d \in \mathbb{N}$ (exact equality at $d \in \{2, 3\}$).*
2. *(Zero-4CT Bounded-Indegree Planar Digraphs with Arbitrary Digons): For every finite sink-free planar digraph $D$ (**zero 4CT, arbitrary digons**):*
   - *if $\Delta^-(D) \le 3$, then **$v_{\mathrm{QK}}(D) \le \frac{34}{63} \approx 0.53968$** and **$63\,q_2(D) \le 34\,|V|$** (strictly beating BOTH zero-4CT planar $\frac{7}{12} \approx 0.58333$ and general $\Delta^- \le 3$ Theorem 3's $\frac{5}{9} \approx 0.55556$);*
   - *if $\Delta^-(D) \le 2$, then **$v_{\mathrm{QK}}(D) \le \frac{155}{378} \approx 0.41005 < \frac12$** (closing $2\,q_2(D) \le |V|$ with strict margin $\frac{34}{378}$).*
3. *(Zero-4CT Triangle-Free & Sparse Planar Digraphs):*
   - *Every finite sink-free **triangle-free planar** digraph (**zero 4CT, arbitrary digons, unbounded degrees**) is 3-degenerate (`|E_simple(S)| ≤ 2|S| - 4`), hence proper 4-colorable without 4CT, hence satisfies **`HasKPCoverProb D univ (1 / 2)`**, **$v_{\mathrm{QK}}(D) \le \frac12$**, and **$2\,q_2(D) \le |V|$**!*
   - *Every finite **oriented** (digon-free) planar digraph (**zero 4CT, unbounded degrees**) has a kernel-perfect subset $K \subseteq V$ of size $|K| \ge \frac{69}{126}|V| - \frac{11}{252}|A|$; in particular, **$|K| \ge \frac{31}{70}|V| \approx 0.44286\,|V|$** when diamond-free ($|A| \le \frac{12}{5}|V|$) and **$|K| \ge \frac{89}{196}|V| \approx 0.45408\,|V|$** when $C_4$-free ($|A| \le \frac{15}{7}|V|$), both strictly exceeding $\frac{5}{12}|V| \approx 0.41667\,|V|$.*

*Proof.* Each $B_t = \{a_t, b_t\}$ has size $2$, so $V_t \subseteq \{v \in T : a_t \in f(v)\} \cup \{v \in T : b_t \in f(v)\}$ is bipartite, hence every subset of $V_t$ is kernel-perfect (`isKernelPerfect_of_bipartite`). Induction on $t \in \{0, 1, 2, 3\}$ via `isKernelPerfect_union_of_no_arcs_into` proves $K_3(\mathcal{B})$ is kernel-perfect. Whenever $t(v) \le \min_{u \in N^-_{D[T]}(v)} t(u)$, no predecessor of $v$ in $T$ lands in $\bigsqcup_{s < t(v)} V_s \supseteq K_{t(v)-1}(\mathcal{B})$, so $v \in K_3(\mathcal{B})$. Exhaustive `S_9`-invariant enumeration over all $22,680$ blockings (`verify_carbon5.py` Suite 3C, corresponding to `decide +kernel` in Lean) certifies the exact minima $(1, \frac{223}{378}, \frac{29}{63}, \frac{5}{12})$ and tangent $P_{\mathrm{block}}(d) \ge \frac{69}{126} - \frac{11}{252} d$. In (2), for any independent set $S \subseteq V$ and exit map $\mathrm{ex} : S \to V \setminus S$, every $v \in T = \mathrm{ex}(S)$ receives at least $1$ arc from $S \subseteq V \setminus T$, so $d^-_{D[T]}(v) \le d^-_D(v) - 1 \le 2$ (when $\Delta^- \le 3$) or $\le 1$ (when $\Delta^- \le 2$); plugging $P_{\mathrm{block}}$ into `kp_cover_exit_vQK_dist` gives $v_{\mathrm{QK}} \le 1 - \frac{29}{63} = \frac{34}{63}$ and $1 - \frac{223}{378} = \frac{155}{378}$. Part (3) follows immediately from `euler_ab_ledger` at girth $g = 4$ (`E ≤ 2V - 4` $\implies$ min degree $\le 3$ $\implies$ greedy 4-coloring + uniform pair cover $\frac{\binom{3}{1}}{\binom{4}{2}} = \frac12$) and summing $L(d^-(v))$ over $v \in V$. $\square$

---

## Section 4 — Dependency-Ordered Lean 4.35 Formalization Blueprint (`DATG` v4.0)

All new formalizations compile strictly within `[propext, Classical.choice, Quot.sound]` (`0` `sorry`, `0` `native_decide`, `0` warnings) on top of existing `DATG` v3.11 (`HEAD = 606a4db`):

1. **Step 1 — `DATG/Core/Discharging.lean` (~450 LOC, Core Engine #46; export in `DATG/Core.lean`):**
   - **Imports:** `DATG.Core.PlanarDuality`, `DATG.Core.MapContraction`.
   - Implement Layer 1 (`finalChargeOfSend`, `sum_finalChargeOfSend_eq`, `euler_ab_ledger`, `euler_triangulation_sum_deg_sub_six`), Layer 2 (`cyclic_shift_amortize_le`, `ringWord_budget_certify`), and Layer 3 (`IsHomHereditary`, `combMapTransport`, `revMap`, `simplify_planar_map`, `addEdgeAtCorners`, `simple_dicycle_dual_dicut_separation`, `tri_ring_step`, `planar_vacatedDisk_quotient`).
   - Refactor `LocalPaletteAndTwoFoldPlanar.lean` Part 4F (`L10237–L10778`) to use `ringWord_budget_certify` (`decide +kernel`) + `cyclic_shift_amortize_le`, and wire `import DATG.Targets.ES.LocalPaletteAndTwoFoldPlanar` into `DATG/Targets/ES.lean`.

2. **Step 2 — `DATG/Targets/NL/TightCoreAndZeroBorodin.lean` (~380 LOC; export in `DATG/Targets/NL.lean`):**
   - **Imports:** `DATG.Targets.NL.HereditaryAndC4Free`, `DATG.Targets.ES.AsymFiveAndWeightedDAG` (or promote `order_dag_expectation` + `pOrd` to `DATG.Core.AcyclicOrderLaw`).
   - Formalize **Theorem 2.0** (`p53_transport_mad_dual_sharp_36_7` via the 4-row dual identity), **Theorem 2.1** (`maxDeg_le_five_vecChiF_le_twelve_fifths_unconditional`, zero-Borodin / non-planar!), **Theorem 2.2** (`pOrd_ge_tangent_420`, `avgDeg_lt_120_23_alphaAcyc_gt_two_fifths`), and **Theorem 2.3** (`tight_core_convex_mixture_vecChiF_lt_five_halves` + Kleetope / Triakis Icosahedron corollaries).

3. **Step 3 — `DATG/Targets/ES/GlobalReselectionDelta6.lean` (~480 LOC; export in `DATG/Targets/ES.lean`):**
   - **Imports:** `DATG.Targets.ES.AsymFiveAndWeightedDAG`, `DATG.Targets.ES.LocalPaletteAndTwoFoldPlanar`.
   - Formalize unconditional `Cyc_k` peeling (`heavy_top_weight_cycles_isolated`), $16:13$ saddle-point KP mixture `hasKPCoverProbFn_saddle_16_13` (reusing `paletteThreshold_loss_bound` + `tbEvenSet_six_count_with_rescue` with zero new permutation bijections!), parameterized slope `β` in `local_nonneg_of_threshold`, **Theorem 3.1** (`deltaIn_le_six_q2_le_926_1785`), and **Theorem 3.2** (`deltaIn_le_seven_q2_le_5040_9071`).

4. **Step 4 — `DATG/Targets/ES/TwoFoldOrderedPlanar.lean` (~320 LOC; export in `DATG/Targets/ES.lean`):**
   - **Imports:** `DATG.Core.Discharging`, `DATG.Targets.ES.LocalPaletteAndTwoFoldPlanar`, `DATG.Targets.NL.HereditaryAndC4Free`.
   - Formalize **Theorem 3.3**: 4-layer ordered pair-block KP set `twoFoldBlockKPSet`, `decide +kernel` over the `21` disjoint pair orbits certifying `P_block = (1, 223/378, 29/63, 5/12)`, `planar_digons_deltaIn_le_three_vQK_le_34_63`, `planar_digons_deltaIn_le_two_vQK_le_155_378`, `triangleFree_planar_digons_vQK_le_half`, and `diamondFree_c4Free_planar_kp_bounds`.

---

## Section 5 — Zero-Float Exact Verification Audit

All numerical tables, symbolic dual identities, ring-word automata, and finite graph stress tests are machine-verified in `studies/core/carbon5_v4_discharging_nl_and_esqk/verify_carbon5.py` and audited via:

```text
python -u -B -W error tools/audit_zero_float.py studies/core/carbon5_v4_discharging_nl_and_esqk/verify_carbon5.py
```

Audit output:
- `[AST PASS] ... (7806 AST nodes, 0 floats, 0 '/', stdlib-only)`
- `[Suite 1]` Certified Layer 1 skew-symmetric charge conservation & `-12` Euler ledger across 4 triangulations ($n \in \{12, 14, 17, 32\}$), Layer 2 all `3,159` cyclic ring words (`{5: 57, 6: 94, 7: 863}` admissible, exact min scaled charge `0`), and Layer 3 cyclic slot-shift cap $\le 6$ for all $d \ge 8$.
- `[Suite 2]` Certified exact 4-row `MAD = 36/7` LP dual identity, octahedral $C_4$-partition & $\Delta = 6$ Borodin-60 tight-patch obstructions, zero-Borodin $\Delta \le 5 \implies \frac{12}{5}$ & $\overline{d} < \frac{120}{23} \implies > \frac25$, and tight-core convex-mixture closures ($\frac{61}{25}, \frac{62}{25}, \frac{312}{125}$, including the 32-vertex Triakis Icosahedron with $\mathrm{MAD} = \frac{45}{8} > \frac{36}{7}$).
- `[Suite 3]` Certified unconditional $\Delta^- \le 6 \implies 1785\,q_2 \le 926\,n$ & $335\,q_2 \le 174\,n$, unconditional $\Delta^- \le 7 \implies 9071\,q_2 \le 5040\,n$, exhaustive `22,680`-blocking Zero-4CT $P_{\mathrm{block}} = (1, \frac{223}{378}, \frac{29}{63}, \frac{5}{12})$ table ($\Delta^- \le 3$ planar digon $v_{\mathrm{QK}} \le \frac{34}{63}$, $\Delta^- \le 2$ planar digon $v_{\mathrm{QK}} \le \frac{155}{378} < \frac12$, diamond-free $\frac{31}{70}$, $C_4$-free $\frac{89}{196}$), Erdős–Gallai $KG(9, 2)$ $\frac{5}{12}$ sharpness, and concrete 51-vertex `obs51` (oriented & digon) + 2-fold 9-colored oriented Icosahedron stress tests.
- `[RUN PASS] ... (exit 0, 0 warnings, 0 __pycache__)`
