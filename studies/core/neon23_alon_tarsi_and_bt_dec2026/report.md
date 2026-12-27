# Neon #23 Report — DATG Core Engine #9 (`CombinatorialNullstellensatz.lean`) & Dec 2026 Bermond–Thomassen Rosetta Stone Extraction

## 1. Executive Summary

We constructed and kernel-verified **DATG Core Engine #9**, [`DATG/Core/CombinatorialNullstellensatz.lean`](file:///C:/Users/briel/code/datg/DATG/Core/CombinatorialNullstellensatz.lean), adding the missing **polynomial / permanent / orientation algebraic wing** together with **Directed Vertex Menger's Theorem** and the **Ai–Yi (Dec 2026) Sharp Fractional Directed-Cycle Packing Theorem** at maximum generality (zero conjecture-specific specialization in `Core`):

| Verification Artifact | Result |
|---|---|
| Lean file | [`DATG/Core/CombinatorialNullstellensatz.lean`](file:///C:/Users/briel/code/datg/DATG/Core/CombinatorialNullstellensatz.lean) (`2,867` LoC) |
| Serialized WSL check (`-DwarningAsError=true`) | **PASS** — exit code `0`, `0` warnings |
| Kernel axiom audit (`Lean.collectAxioms`) | **PASS** — `thms=45`, `used=[propext, Classical.choice, Quot.sound]`, `bad=0` |
| Forbidden-token & artifact hygiene | `0` forbidden tokens, `0` `.olean` files inside `C:\Users\briel\code\datg` |
| Exact zero-float verification script | [`verify_neon23.py`](file:///C:/Users/briel/code/datg/studies/core/neon23_alon_tarsi_and_bt_dec2026/verify_neon23.py) — **AST PASS** (`6,795` nodes, `0` floats, `0` `/`, stdlib-only) & **RUN PASS** (exit `0`, `0` warnings, `0` `__pycache__`) |

---

## 2. Formalized Core Engine Inventory (`DATG.Core.CombinatorialNullstellensatz`)

All 45 audited theorems live in `DATG.Core.CombinatorialNullstellensatz` and bridge natively to `DATG.Core.Coverage.Digraph V` and `DATG.Core.DPCG` minimax duality:

### §1. Alon's Combinatorial Nullstellensatz (1999), Permanent Nonvanishing & Cauchy–Davenport
- `combinatorial_nullstellensatz_I` / `mem_ideal_span_vanishingPoly`: Full Theorem I over arbitrary commutative integral domains `R` (`[Fintype σ] [CommRing R] [IsDomain R]`), yielding explicit quotients `h i` with `f = ∑ i, h i * ∏_{s ∈ S i} (X i - C s)` and explicit degree bound `h i ≠ 0 → (h i).totalDegree + (S i).card ≤ f.totalDegree` (proved via `totalDegree_mul_vanishingPoly` and `degLex`).
- `combinatorial_nullstellensatz_finsupp` / `combinatorial_nullstellensatz`: Full Theorem II with relaxed degree hypothesis `f.totalDegree ≤ ∑ i, t i`, `coeff t f ≠ 0`, `∀ i, t i < (S i).card`.
- `coeff_ones_linearProdPoly` / `permanent_nonzero_of_grid`: Exact multilinear coefficient identity `[∏_j X_j] ∏_i (∑_j A_{ij} X_j - b_i) = A.permanent` (valid over ANY `CommRing R`) and the Alon–Tarsi Permanent Nonvanishing Lemma (`A.permanent ≠ 0`, `|S_j| ≥ 2` ⇒ `∃ x ∈ ∏ S_j, ∀ i, (Ax)_i ≠ b_i`).
- `cauchy_davenport`: Full Cauchy–Davenport Theorem `min p (|A| + |B| - 1) ≤ |A + B|` in `ZMod p` via Combinatorial Nullstellensatz.

### §2. Alon–Tarsi Theorem (1992) — Graph Polynomial, Eulerian Subdigraphs & List-Coloring
- `graphPoly R D = ∏_{(u,v) ∈ A(D)} (X u - X v)` on any finite loopless `DATG.Core.Coverage.Digraph V` (digons allowed!).
- `graphPoly_coeff_eq_eulerian_diff`: Exact identity `[∏_v X_v^{d^+(v)}] P_D(X) = |EE(D)| - |EO(D)|` over ANY commutative ring `R`, with no sign ambiguity.
- `alon_tarsi_list_coloring_domain` (any integral domain `R` of arbitrary characteristic when `(|EE| : R) ≠ (|EO| : R)`), `alon_tarsi_list_coloring_charZero` (any char-0 integral domain), and `alon_tarsi_list_coloring` (type-agnostic over ANY `[DecidableEq α]` by finite injection into `ℤ`).
- `eulerian_op_card_eq` / `alon_tarsi_inDeg_list_coloring`: Exact reversal symmetry `(|EE(D^op)|, |EO(D^op)|) = (|EE(D)|, |EO(D)|)` giving simultaneous `(d_D^- + 1)`-choosability.
- `oddEulerian_eq_empty_of_no_odd_cycle` / `alon_tarsi_no_odd_cycle_list_coloring`: Cycle-peeling proof that every digraph with no odd directed cycle satisfies `EO(D) = ∅` and `|EE(D)| ≥ 1`, hence is `(d_D^+ + 1)`-choosable.
- `eulerian_card_of_acyclic` / `alon_tarsi_acyclic_list_coloring` (`|EE| = 1, |EO| = 0` for every acyclic digraph) and `alon_tarsi_bipartite_list_coloring` (every orientation of a bipartite graph has `EO(D) = ∅` and is `(d_D^+ + 1)`-choosable).

### §3. Directed Vertex Menger & Ai–Yi (Dec 2026) Sharp Fractional Cycle Packing
- `directed_menger`: Full self-contained Directed Vertex Menger's Theorem via Göring's (2000) arc-deletion induction (no augmenting-path/flow boilerplate).
- `outBoundary_submodular` & `closedWalk_price_ge_two`: Submodularity of `b(Y) = |N^+(Y) \ Y|` and closed-walk price floor `≥ 2`.
- `ai_yi_cycle_price_on` / `ai_yi_cycle_price_ge_delta_add_one` (Ai–Yi Dec 2026, Theorem 3.1): Every nonempty finite loopless digraph with `δ^+(D) ≥ r ≥ 1` satisfies `∑ v, z v ≥ r + 1` for every feasible cycle price vector `z(C) ≥ 2`.
- `ai_yi_fracFVS_ge` & `ai_yi_fractional_cycle_packing_ge` (Ai–Yi Dec 2026, Theorem 1.3): Bridged directly to `DATG.Core.DPCG.tauStar_eq_nuStar`, proving `ν_cyc*(D) = τ_fvs*(D) ≥ (δ^+(D) + 1) / 2` together with explicit attainment of an optimal fractional directed-cycle packing `y`.
- `frac_acyclic_cover_lower_bound` & `girth_mul_minOutDeg_add_one_le`: Immediate general corollaries giving `(r + 1)/2 ≤ |V| (1 - 1/χ)` for any fractional acyclic cover of weight `χ`, and `g (r + 1) ≤ 2 |V|` for girth `≥ g`.

---

## 3. Dec 2026 Bermond–Thomassen (`arXiv:2612.36586`, `BT.tex`) Rosetta Stone Extraction

Reading `BT.tex` (Ai–Yi, Dec 22, 2026, proving `f(k) = 2k - 1` for `k ≥ 10^{9000}`) decomposes its machinery into **five modular engines**, cleanly separating **zero-threshold universal engines** from **asymptotic rounding engines**:

| Engine in `BT.tex` | Statement / Mechanism | Threshold | Formalized / Status |
|---|---|---|---|
| **A. Minimal Full Set + Menger Doubling** (`§3, Thm 3.1 & 1.3`) | `b(Y) = \|N^+(Y) \ Y\|` submodular; minimal full `Q` (`b(Y) + \|Y ∩ Q\| ≥ r`); Case `\|Q\| > r` peels disjoint maximal tight sets, Case `\|Q\| = r` builds Menger linkages from each `N^+(p)` to `Q` and double-counts closed walks `⇒ ν_cyc* = τ_fvs* ≥ (r+1)/2`. | **None (`r ≥ 1`)** | **Formalized in `CombinatorialNullstellensatz.lean` §3** |
| **B. Directed-Ball Integration + `QFree(3)` Variance Slack** (`§4, Lem 4.1`) | Integrates `B_ξ = {j : d_{ij} + z_j ≤ ξ}` over `ξ ∈ (z_i, 1)` using Thm 3.1 on `B_ξ`, retains pair slack `s_{ij}`, builds weighted triangle-free oriented graph `Θ` (`QFree(3)`!), contradicts `δ_w^+(Θ) < (1/2) Λ` `⇒ \|z\| - r ≥ κ Λ_z` (`κ = 1/2000`). | **None (`r ≥ 1`)** | Candidate for dedicated `DATG.Core.CyclePacking` module |
| **C. Concave-Regularized Row Potential** (`§6, L6.1–P6.5`) | Keeps all rows `A_i(S) = N^+(i) ∩ S` even after vertex deletions; minimizes `F_S(π) = z(S) - τ(∑ π_i^{1-1/L} + log(1 + E_S(π)/T))`; Bernstein sampling deletes cycles with `ΔF < 2 + 4T/r(S)` `⇒ δ^+ ≤ 2ν + O(log^3 d)`. | Asymptotic (`d ≥ 10^{9000}`) | Asymptotic probabilistic rounding |
| **D. Reachability Linkage & Root Separation** (`§2 L2.2–2.4`, `§9 L9.1`) | Menger-based linkage under bounded origins (`L2.2–2.3`), reciprocal pair matching (`L2.4`), and random-subset Menger separators bounding exterior origins (`L9.1`). | `L2.2–2.4`: **None**; `L9.1`: probabilistic | `L2.2–2.4` are pure finite combinatorics |
| **E. Two-Rule Disjoint DAG Continuation & Local Exchange** (`§13, L13.3–L13.6`) | In ANY finite DAG `D`, two distinct starts `x_1, x_2` with independent stopping sets `E_1, E_2` and extension sets `\|N_ι(v)\| ≥ 2` extend greedily in topological order to two vertex-disjoint paths (`L13.3`); forces `δ^+(G^+) ≥ 3` and closes via Thomassen `f(2) = 3`. | **None** (`L13.3` is 100% general!) | Pure DAG engine; reusable for small-`k` BT & `NL` |

### 3.1 Exact Bridges from `ν_cyc*(D) = τ_fvs*(D) ≥ (δ^+ + 1)/2` & Lemma 4.1 to DATG Targets

#### (1) Neumann–Lara (`NL` — Fractional Dichromatic Number `vec_chi_f`)
For any fractional acyclic cover `w` of total mass `χ = ∑_I w_I > 0`, every acyclic subset `I` misses at least one vertex of every directed cycle `C`. Setting `x_v = (1/χ) ∑_{I ∌ v} w_I = 1 - (1/χ) ∑_{I ∋ v} w_I ≤ 1 - 1/χ` defines a feasible fractional feedback vertex set (`∑_{v ∈ C} x_v ≥ 1` for every directed cycle `C`). Hence (`frac_acyclic_cover_lower_bound`, formalized in Lean):
$$\frac{\delta^+(D) + 1}{2} \le \tau_{\mathrm{fvs}}^*(D) \le n \left(1 - \frac{1}{\vec{\chi}_f(D)}\right) \quad\Longrightarrow\quad \vec{\chi}_f(D) \ge \frac{2n}{2n - \delta^+(D) - 1}.$$
- **Exact sharpness:** Tight on every directed cycle `C_g` (`vec_chi_f = g/(g-1) = 2g/(2g - 2)`) and on `K_2^*` (`vec_chi_f = 2`).
- **Lift into Ai–Yi Lemma 4.1 at the `NL` threshold `vec_chi_f ≤ 2`:** Whenever `vec_chi_f(D) ≤ 2`, `x_v = P_{I ∼ π}(v ∉ I) ≤ 1/2`, so **`z_v = 2 x_v ∈ [0, 1]` is automatically a `[0, 1]`-bounded feasible cycle price vector**! Thus Ai–Yi's Lemma 4.1 applies directly to every digraph with `vec_chi_f(D) ≤ 2`, yielding `2n(1 - 1/vec_chi_f) - δ^+(D) ≥ κ Λ_z`.
- **Obstruction for planar `NL` (`δ^+ ≤ 2`):** Every planar oriented graph has `|A| ≤ 3n - 6`, so `δ^+(D) ≤ 2`; Theorem 3.1 yields `ν_cyc*(D) = τ_fvs*(D) ≥ 3/2` when `δ^+ = 2`, which is consistent with `vec_chi_f ≤ 2` (indeed the 2-regular octahedron achieves `ν_cyc* = 2 ≥ 3/2` and `vec_chi_f = 3/2 ≥ 4/3`). Thus Theorem 3.1 gives an unconditional lower bound on `vec_chi_f`, not an upper bound proving `vec_chi ≤ 2`.

#### (2) Caccetta–Häggkvist (`CH(q)` — Two-Way Rosetta Stone Equivalence with Lemma 4.1!)
1. **Direct Theorem 3.1 Corollary (formalized as `girth_mul_minOutDeg_add_one_le`):** In a `QFree(q)` digraph (girth `g ≥ q + 1`), the constant price `z_v = 2 / g ∈ [0, 1]` is feasible, immediately yielding:
   $$g (\delta^+(D) + 1) \le 2n \quad \Longleftrightarrow \quad \delta^+(D) \le \frac{2n}{q + 1} - 1.$$
2. **Discovery — Two-Way Bridge between Ai–Yi Lemma 4.1 (`|z| - r ≥ κ Λ_z`) and `CH(q)`:**
   - **Forward (`Lemma 4.1 ⇒ CH(q)`):** Evaluating `|z| - δ^+(D) ≥ κ Λ_z` at `z_v = 2 / (q + 1)` gives
     $$\delta^+(D) \le \frac{2n}{q+1}\left(1 - \kappa \frac{q-1}{q+1}\right).$$
     At Ai–Yi's conjectured optimal constant `κ^* = 1/2` (`BT.tex` §14), this collapses algebraically to
     $$\delta^+(D) \le \frac{q + 3}{(q + 1)^2}\, n = \frac{n}{q} + \frac{(2q - 1)\, n}{q(q + 1)^2},$$
     which gives `3/8 n` for `CH(3)`, `7/25 n` for `CH(4)`, `2/9 n` for `CH(5)`, and matches the **exact leading constant `1/q` of Caccetta–Häggkvist** for all `q`!
   - **Backward (`CH(3)` lives INSIDE Lemma 4.1!):** In Steps 3–4 of `BT.tex` (`L4.1`, lines 646–715), Ai–Yi define the auxiliary oriented graph `Θ` on `V_+` by putting `i → j` when `s_{ij} < λ_i λ_j / 3`, which enforces `d_{ij} + (z_j - z_i)/2 < 2/3` and **forbids directed triangles (`Θ ∈ QFree(3)`)**! They then finish by the classical 1-shell weighted `CH(3)` contradiction `δ_w^+(Θ) < (1/2) Λ(V_2)`. Replacing threshold `1/3` with `1 - 2/q` makes `Θ ∈ QFree(q)`, and substituting Shen's `0.3465` (or `CH(3)`'s `1/3`) in Step 4 directly increases `κ`!
   - **Exact Rational Probe of `κ^*` (`verify_neon23.py` §5):** Exhaustive exact rational searches over feasible `z ∈ [0, 1]^V` on `C_3, C_4, C_5, T_5`, source-augmented cycles, and bowtie cycles all stayed strictly above `1/2`; on `CH(q)` circulants `C(q r + 1; 1, …, r)` at `z_v = 2/(q+1)`, `(|z| - r)/Λ_z → (q+1)/(2q) > 1/2`, tending to `1/2` as `q → ∞` (e.g., `62526/122549 ≈ 0.5102` at `q = r = 50`).
3. **Row-Expectation Consequence of Theorem 1.3:** In any `r`-out-regular digraph, normalizing an optimal fractional cycle packing of weight `≥ (r+1)/2` yields a cycle distribution `C` such that **`𝔼[|N^+(i) ∩ C|] ≤ 2r/(r+1) < 2` simultaneously for every vertex `i`**.

#### (3) Woodall's Conjecture (`τ_dicut = ν_dijoin`) — Exact Planar Duality Distinction
Applying Theorem 1.3 to the **line digraph `L(D)`** (whose vertices are arcs of `D` and `δ^+(L(D)) ≥ δ^+(D)`) immediately yields an arc-disjoint fractional cycle packing bound `ν_arc-cyc*(D) = τ_fas*(D) ≥ (δ^+(D) + 1)/2`. However, under planar duality, directed cycles correspond to minimal dicuts (`girth(D^*) = τ_dicut(D)`) and feedback arc sets correspond to dijoins:
- **Lucchesi–Younger** packs dicuts (`ν_dicut = τ_dijoin`) `↔` planar dual packs cycles vs min feedback arc set (`ν_arc-cyc = τ_fas`, integer gap exists on non-planar digraphs!).
- **Woodall** packs dijoins (`ν_dijoin = τ_dicut`) `↔` planar dual packs **feedback arc sets** (`ν_fas(D^*) = girth(D^*)`), which is the *transpose* packing–covering direction to Bermond–Thomassen. Hence Ai–Yi's fractional cycle packing does not directly collapse Woodall's integrality gap.

#### (4) Lifting `F(S)` and Path Exchange to `CH(q)`, `NL`, and Small-`k` BT (`k = 3, 4`)
- **Row potential `F(S)`:** Does **not** lift to `CH(q)` cycle-avoidance directly because `F(S)` drives *sequential deletion of cheap cycles `z(C) < 2`*, whereas `QFree(q)` forbids short cycles altogether (instead, `CH(q)` uses the *static contrapositive* `Lemma 4.1`!). For small-`k` BT (`k = 3, 4`), `F(S)`'s `O(log^3 d)` error overwhelms `d = 5, 7`.
- **Two-Rule Disjoint DAG Continuation (`L13.3`) & Menger Linkages (`L2.2–L2.4`):** Completely **threshold-free**. `L13.3` is a clean standalone DAG theorem that directly supports small-`k` BT (`k = 3, 4`) path-exchange arguments and could pair with `HoleRotation` on `NL`.
- **Modularity Recommendation:** `Thm 3.1`, `directed_menger`, and `Thm 1.3` are already cleanly formalized in `DATG.Core.CombinatorialNullstellensatz` §3. If future work formalizes `Lemma 4.1` (directed-ball integral + `QFree(3)` weighted out-degree reduction) and `L2.2–L2.4` + `L13.3`, those ~600–800 lines warrant a dedicated `DATG.Core.CyclePacking` module importing `CombinatorialNullstellensatz`.

---

## 4. Alon–Tarsi × DATG Cross-Target Applications (Exact Zero-Float Verification)

All computations below were verified with zero floats and zero raw `/` via [`verify_neon23.py`](file:///C:/Users/briel/code/datg/studies/core/neon23_alon_tarsi_and_bt_dec2026/verify_neon23.py):

### 4.1 Exact Graph Polynomial Coefficient vs `|EE(D)| - |EO(D)|` (11 Benchmarks)
Direct sparse multivariate expansion of `P_D(X) = ∏_{(u,v) ∈ A(D)} (X_u - X_v)` matched `|EE(D)| - |EO(D)|` and reversal symmetry `(|EE(D^op)|, |EO(D^op)|) = (|EE(D)|, |EO(D)|)` with 100% exactness on all 11 test digraphs, including:
- **Digon `K_2^*`:** `|EE| = 2, |EO| = 0, coeff = +2` (confirming Alon–Tarsi holds cleanly even with digons!).
- **2-regular Octahedron (`K_{2,2,2}`):** `Δ^+ = 2, |EE| = 22, |EO| = 16, coeff = +6 ≠ 0` — directly certifying **3-choosability (`AT(K_{2,2,2}) = 3`)** via our Lean theorem `alon_tarsi_list_coloring`!
- **Regular Tournament `T_5`:** `Δ^+ = 2, |EE| = 12, |EO| = 12, coeff = 0` — exact cancellation forced by the Alon–Tarsi contrapositive since `χ(K_5) = 5 > Δ^+ + 1 = 3`!

### 4.2 Exhaustive Planar Orientation Audit (`AT` vs Neumann–Lara `vec_chi ≤ 2`)

| Planar Graph `G` | Total Orientations | `|EE| ≠ |EO|` | `|EE| = |EO|` (cancel) | `AT(G)` | `max |EO|` | `NL` (`vec_chi ≤ 2`) |
|---|---:|---:|---:|---:|---:|---:|
| `K_4` (triangulation) | `64` | `24` (`= 4!`, transitive) | `40` (all cyclic!) | `4` | `2` | `64 / 64` |
| Wheel `W_4` | `256` | `208` | `48` | `3` | `4` | `256 / 256` |
| Triangular prism | `512` | `408` | `104` | `3` | `4` | `512 / 512` |
| Octahedron (`K_{2,2,2}`) | `4,096` | `3,488` | `608` | `3` | `22` | `4,096 / 4,096` |
| Cube `Q_3` (bipartite) | `4,096` | `4,096` (100%!) | `0` | `3` | `0` | `4,096 / 4,096` |

- **Crisp Structural Corollary (`K_4` Alon–Tarsi Rigidity):** On `K_4`, `|EE(D)| ≠ |EO(D)|` holds **if and only if** `D` is acyclic (`24 = 4!` transitive orientations); every cyclic orientation has `|EE| = |EO|` (either `Δ^+ = 2 < χ(K_4) - 1`, or `Δ^+ = 3` with a directed `C_3` and a source/sink giving `|EE| = |EO| = 1`).
- **Planar Bipartite `Q_3`:** Confirms our formalized `alon_tarsi_bipartite_list_coloring` on all `4,096` orientations (`max |EO| = 0`), with `AT(Q_3) = 3`.

### 4.3 Permanent Nonvanishing, `per(I+A)`, `det(I-A)` & Exact `T_7` vs `P_7` Separation

Across all 11 `CH(q)` / `ES-QK` / `NL` benchmarks, we verified the exact cycle-packing identities
$$\operatorname{per}(I + A) = \sum_{\mathcal{C}\text{ vtx-disj. packing}} 1 \ge 1, \qquad \det(I - A) = \sum_{\mathcal{C}\text{ vtx-disj. packing}} (-1)^{|\mathcal{C}|},$$
and extracted explicit `x ∈ {-1, +1}^n` grid-nonvanishing witnesses for `(I + A) x` (`∀ i, ((I + A)x)_i ≠ 0`), instantiating `permanent_nonzero_of_grid`:

| Benchmark Digraph (`n`, `δ^+`, `g`) | `per(A)` | `per(I+A)` | `det(I-A)` | `ν_cyc` | `ν_cyc* = τ_fvs*` | `(δ^+ + 1)/2` | `vec_chi_f` | `2n/(2n-δ^+-1)` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `K_5^*` (`5, 4, 2`) | `44` | `120` | `0` | `2` | `5/2` | `5/2` (sharp) | `5` | `2` |
| `T_5` (`5, 2, 3`) | `2` | `13` | `-11` | `1` | `5/3` | `3/2` | `5/3` | `10/7` |
| **`T_7` (`7, 3, 3`)** | **`31`** | **`144`** | **`-86`** | **`2`** | **`7/3`** | `2` | **`7/4`** | `7/5` |
| **`Paley P_7` (`7, 3, 3`)** | **`24`** | **`144`** | **`-128`** | **`2`** | **`7/3`** | `2` | **`7/3`** | `7/5` |
| `C(7; 1, 2)` `QFree(3)` (`7, 2, 4`) | `2` | `31` | `-29` | `1` | `7/4` | `3/2` | `7/5` | `14/11` |
| `C(8; 1, 2)` `QFree(3)` (`8, 2, 4`) | `2` | `49` | `-45` | `2` | `2` | `3/2` | `4/3` | `16/13` |
| `C(9; 1, 2)` `QFree(4)` (`9, 2, 5`) | `2` | `78` | `-76` | `1` | `9/5` | `3/2` | `9/7` | `6/5` |
| `C(10; 1, 2, 3)` `QFree(3)` (`10, 3, 4`) | `125` | `888` | `-484` | `2` | `5/2` | `2` | `10/7` | `5/4` |
| Octahedron 2-reg (`6, 2, 3`) | `8` | `17` | `-7` | `2` | `2` | `3/2` | `3/2` | `4/3` |

- **Notable Spectral/Permanent Separation (`T_7` vs `P_7`):** Both 3-regular 7-vertex tournaments share identical `per(I + A) = 144`, `ν_cyc = 2`, and `ν_cyc* = τ_fvs* = 7/3`, yet `det(I - A)` separates them sharply (`-86` vs `-128`, decomposing `144 = 1 + 115 + 28` single/double cycle packings in `T_7` vs `1 + 136 + 7` in `P_7`), mirroring `per(A)` (`31` vs `24`) and `vec_chi_f` (`7/4` vs `7/3`).
- **Exact `CH(q)` Bound Table from Ai–Yi Lemma 4.1 (`κ = 1/2000` vs conjectured `κ^* = 1/2`):**

| `q` | Ai–Yi Thm 3.1 `2/(q+1)` | Lem 4.1 (`κ = 1/2000`) | Lem 4.1 (`κ = 1/2`) `= (q+3)/(q+1)^2` | `CH(q)` Conjecture `1/q` |
|---:|---:|---:|---:|---:|
| `2` | `2/3` | `5999/9000` | `5/9` | `1/2` |
| `3` | `1/2` | `3999/8000` | `3/8` | `1/3` |
| `4` | `2/5` | `9997/25000` | `7/25` | `1/4` |
| `5` | `1/3` | `2999/9000` | `2/9` | `1/5` |
| `10` | `2/11` | `21991/121000` | `13/121` | `1/10` |
