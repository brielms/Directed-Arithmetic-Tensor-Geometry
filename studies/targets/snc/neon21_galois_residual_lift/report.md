# Neon #21 — Rosetta Stone Strike: Self-Contained Weighted SNC in DATG Lean 4.35 & All-`q` (`CH(q)`) / `ES-QK` Galois-Residual Lift Analysis

**Date:** 2026-12-27  
**Lean Module:** [`DATG/Targets/SNC.lean`](file:///C:/Users/briel/code/datg/DATG/Targets/SNC.lean) (2,328 lines, 75 non-private kernel theorems, 0 warnings, axioms `⊆ {propext, Classical.choice, Quot.sound}`)  
**Exact Verification Script:** [`verify_neon21.py`](file:///C:/Users/briel/code/datg/studies/targets/snc/neon21_galois_residual_lift/verify_neon21.py) (6,339 AST nodes, 0 floats, 0 `/`, stdlib-only, exit 0)

---

## Executive Summary

Starting from Bourneuf–Charbit–Coulomb–Thomassé's short proof of Seymour's Second Neighborhood Conjecture (`arXiv:2611.32872`, Nov 24, 2026) and the Seacrest–OpenAI arc-deletion reduction, we execute a two-part Rosetta Stone strike inside DATG:

1. **Zero-Blowup Self-Contained Weighted & Unweighted SNC in Lean 4.35 (`DATG/Targets/SNC.lean`):**
   - Completely eliminates OpenAI's transitive-tournament blowup (`TransitiveBlowup.lean`) and generic-rank linear algebra (0 `OAI` imports): closed-shell contraction `b_w(X^+) < b_w(X)` follows in 3 lines directly from `SubsetDeficit` via `(X^+)^+ \ X^+ ⊆ N^+(N^+(X)) \ N^+(X)`.
   - Proves a **brand-new Full Weighted Saturation-Contraction Theorem** (`weighted_residual_le_of_saturated`): for **every** vertex weight `w : V → ℕ` (allowing zeros!) and **every** `b_w`-saturated oriented extension `H ⊇ G`, the symmetric pair-energy potential `Φ_w(H) = ∑_v w(v) · b_w(H_v)` satisfies `Φ_w(G \ H) ≤ Φ_w(H)`.
   - Proves **Integer and Real Vertex-Weighted SNC** (`weighted_seymour_second_neighborhood_theorem`, `real_weighted_seymour_second_neighborhood_theorem`), **Unweighted SNC** (`seymour_second_neighborhood_theorem`), and direct **DPCG bridges** (`weighted_seymour_of_dpcg_simpleDigraph`, `seymour_of_dpcg_simpleDigraph`).

2. **Brand-New All-`q` DATG Theorems (Both Halves of the Reduction/Endomorphism Engine Lift to ALL `q ≥ 2`!):**
   - **All-`q` Left-Galois Residual `QFree(q)` Preservation (`galoisResidualK_expandK_qfree`, `galoisResidual_expand_mem_extQ`):** For every `q ≥ 1`, every `k` with `k + 1 ≤ q`, and every `QFree(q)` supergraph `H ⊇ G`, `(G^k \ H)^{+k}` is unconditionally `QFree(q)`. At `k = 1` (`q ≥ 2`), `H ↦ (G \ H)^+` is a universal endomorphism of the `QFree(q)` extension poset `Ext_q(G)`.
   - **All-`q` Weighted Seacrest–DATG `SubsetDeficit` & Shell Contraction (`allQ_weighted_subsetDeficit`, `allQ_weighted_shell_contraction`):** For every `q ≥ 2` and `w : V → ℕ`, an order-minimal then arc-minimal `QFree(q)` counterexample to weighted `SNC(q)` (`∃ v, w(B_q^+(v) \ B_1^+(v)) ≥ (q - 1) · w(N_G^+(v))`, which implies `CH(q)`) is strongly connected and satisfies `w(S^{+q} \ S^+) < (q - 1) · w(S^+ \ S)` for every nonempty proper `S ⊆ V`.

3. **Sharp `q = 3` Bifurcation Wall & Minimal Obstruction Witnesses:**
   - The `k ≥ 2` residual `R^{(k)} = G^k \ H` preserves `QFree(q)` but loses `G ⊆ (R^{(k)})^{+k}` as soon as `k = 2` (on `G = H = C_4`, `R^{(2)}_v = ∅`; artificially forcing `v ∈ R^{(2)}_v` creates the 2-cycle `0 ↔ 2`).
   - At `k = 1`, `Φ_1(G \ H) ≤ Φ_1(H)` holds exhaustively for all strongly connected `QFree(3)` digraphs on `n ≤ 5` (all 16 `C_4`-supergraphs + `C_5` + `C_4`), then **breaks sharply**:
     - `n = 5` (non-SC, maximal `Ext_3`): `Φ_1(H_5) = 2 < 3 = Φ_1(G_5 \ H_5)`.
     - `n = 6` (strongly connected, maximal AND globally `Φ_1`-minimizing in `Ext_3`): `Φ_1(H_6) = 8 < 9 = Φ_1(G_6 \ H_6)`, with **total boundary disjointness** `B_R ∩ (B_H ∪ B_H^op) = ∅` and all 4 missing pairs of `H_6` **doubly blocked as antipodal pairs of directed `C_4`s**.
     - `n = 7` (strongly connected, universal tie-breaking obstruction): **all 17 / 17 global `Φ_1`-minimizers** in `Ext_3(G_7)` satisfy `Φ_1(G_7 \ H) ∈ {11, 12} > 10 = Φ_1(H)`.
   - Higher-shell potentials: `b_2(X) = |X^{+2} \ X^+|` fails submodularity already on `P_3` (`n = 3`), while `b_{12}(X) = |X^{+2} \ X|` **is** submodular (`weightedReachBoundary_submodular`, proved in Lean for all `k`) yet still violates `Φ_{12}(G \ H) ≤ Φ_{12}(H)` on maximal `Ext_3` at `n = 5` (`3 < 4`).

4. **Exact `ES-QK` (`q = 2` Sibling) Sign-Inversion Equivalence & Decoupling:**
   - Proved in Lean (`halfWeight_ge_half_iff_boundary_contraction`): for every quasi-kernel `Q` of `D` and weight `f : V → ℝ`,
     $$\tfrac{1}{2} f(V) \le h_f(Q) \iff b_{D^{\mathrm{op}}, f}(Q^+) \le b_{D^{\mathrm{op}}, f}(Q).$$
   - Thus `ES-QK` (`γ_cov^{(1/2)} ≥ 1/2`) asks for an independent absorbing set `Q` that **contracts**, the exact opposite sign of weighted SNC's local **expansion** `b_{D^{\mathrm{op}}, f}(\{v\}^+) \ge b_{D^{\mathrm{op}}, f}(\{v\})`.
   - Verified on a strongly connected 7-vertex oriented graph `G_es` where **6 of 7 vertices** `{0, 1, 2, 3, 4, 6}` are Seymour vertices while the **unique** minimum out-quasi-kernel `{5}` is strictly anti-Seymour (`|N^+(5)| = 4 > 2 = |N^{++}(5)|`, `h_1({5}) = 9/2 > 7/2`), and verified that `H ↦ (G \ H)^+` is **non-monotone** for `q_2` in both directions (`2 → 3` and `2 → 1` on `n = 7`).

---

## Section 1: Zero-Blowup Weighted & Unweighted SNC (`DATG/Targets/SNC.lean`)

### 1.1 Elimination of Transitive Blowup and Generic Rank

In OpenAI's 43-file proof (`OAI.Combinatorics.SecondNeighborhood`), `TransitiveBlowup.lean` and the 18-file generic-rank linear algebra stack were needed solely to upgrade Seacrest–OAI's `SubsetDeficit` (`|N^+(N^+(S)) \ N^+(S)| < |N^+(S) \ S|`) into `StrictSubsetGrowth` (`|S| + |N^+(N^+(S))| < 2 |N^+(S)|`) and then derive a rank contradiction.

By coupling Seacrest–OAI's arc-deletion directly to Bourneuf–Charbit–Coulomb–Thomassé's saturation-contraction engine, we need only closed-shell contraction `b_w(S^+) < b_w(S)`, where `S^+ = S ∪ N_G^+(S)` and `b_w(X) = w(X^+ \ X)`. Because
$$(S^+)^+ \setminus S^+ = N_G^+(S \cup N_G^+(S)) \setminus (S \cup N_G^+(S)) \subseteq N_G^+(N_G^+(S)) \setminus N_G^+(S),$$
closed-shell contraction is a 3-line inclusion corollary of `SubsetDeficit`.

### 1.2 Full Weighted Saturation-Contraction Theorem (Arbitrary `w : V → ℕ`, Including Zeros)

Let `b_w(X) = ∑_{y ∈ X^+ \ X} w(y)` and `Φ_w(H) = ∑_{v ∈ V} w(v) · b_w(H_v)`. We lift `arXiv:2611.32872` Theorem 1 to **all** nonnegative integer vertex weights `w : V → ℕ` (with zero positivity assumption!) via three ingredients:

1. **Pointwise Submodularity (`weightedExpansion_submodular`, `weightedReachBoundary_submodular`):** For any monotone union-preserving closure `cl` (`cl(X ∪ Y) = cl(X) ∪ cl(Y)`), the indicator `1_{y ∈ cl(X) \ X}` is submodular pointwise in `y`. Multiplying by `w(y) ≥ 0` and summing proves `b_w(X ∩ Y) + b_w(X ∪ Y) ≤ b_w(X) + b_w(Y)` (and likewise for `k`-step boundaries `w(X^{+k} \ X)`).
2. **Weighted Tournament Pair-Energy Base Case (`weighted_residual_le_of_tournament`):** Writing
   $$\Phi_w(R) = \sum_{(v, y) \in \mathcal{B}_R} w(v)\,w(y), \qquad \Phi_w(H) = \sum_{(v, y) \in \mathcal{B}_H} w(v)\,w(y),$$
   the orientation-preserving injection `f : B_R → B_H` mapping `(v, y) ↦ (v, y)` if `y →_H v` and `(v, y) ↦ (y, v)` if `v →_H y` preserves the symmetric weight product `w(v) w(y) = w(y) w(v)` identically.
3. **Decoupled `b_w`-Saturation & `weightLift` Hall Transport (`weighted_residual_le_of_saturated`):**
   Define `H` to be `b_w`-saturated (`IsWeightedSaturated G w H`) if for every vertex `v` and every oriented-valid superset `S ⊇ H_v` (with `∀ y ∈ S, ¬ H.adj y v`), `b_w(H_v) ≤ b_w(S)`. At `w ≡ 1`, this is equivalent to global saturation (`isSaturated_iff_isWeightedSaturated_ones`).
   - Given a non-adjacent pair `(z, u₀)` in `H` and non-neighbor set `U` of `z`, we choose `H' ⊇ H` fixing `H'_v = H_v` for `v ∉ U` and adding `u → z` for `u ∈ U` to minimize the **unweighted** sum `Ψ_w(H') = ∑_v b_w(H'_v)`. This guarantees `H'` is `b_w`-saturated at **every** vertex (even where `w(v) = 0`!) and gives `b_w(H'_u) ≤ b_w(H_u ∪ R'_x)` at every `u ∈ U`.
   - For `S ⊆ U`, `b_w`-saturation at `z` gives `w(S^+ \ (H_z)^+) ≥ w(S)`. Lifting each vertex `v` to `w(v)` copies via `weightLift w A = {(x, i) : x ∈ A, i < w(x)}` converts weighted expansion into ordinary unweighted Hall's condition `|X| ≤ |X.biUnion nbr|`, yielding an injection `matchFn : weightLift w U → weightLift w V` via Mathlib's `Finset.all_card_le_biUnion_card_iff_existsInjective'`.
   - Interval monotonicity (`b_w(R_x) ≤ b_w(T)` for `R_x ⊆ T ⊆ R'_x`) plus submodularity gives `b_w(H'_u) - b_w(H_u) ≤ b_w(R'_x) - b_w(R_x)` for each matched pair, summing to `Φ_w(H') - Φ_w(H) ≤ Φ_w(R') - Φ_w(R)`.

### 1.3 Real-Weighted Lift (`w : V → ℝ_{\ge 0}`)

From `weighted_seymour_second_neighborhood_theorem` (`w : V → ℕ`), if a counterexample `(G, w)` with `w : V → ℝ_{\ge 0}` existed, let `δ = min_v (w(N^+(v)) - w(N^{++}(v))) > 0` and pick `K ∈ ℕ` with `K > |V| / δ`. Applying integer-weighted SNC to `w_K(u) = ⌊K · w(u)⌋` yields a vertex `v` with `K · w(N^+(v)) - |V| ≤ w_K(N^+(v)) ≤ w_K(N^{++}(v)) ≤ K · w(N^{++}(v))`, contradicting `K · δ > |V|` (`real_weighted_seymour_second_neighborhood_theorem`).

---

## Section 2: All-`q` Left-Galois Residual Engine & Sharp `q = 3` Bifurcation Wall

### 2.1 Universal `QFree(q)` Preservation & `Ext_q(G)` Endomorphism

For any `k ≥ 0` and supergraph `H ⊇ G`, define the `k`-step Left-Galois residual
$$R^{(k)}_v = (G^k \setminus H)_v := \bigcap_{u : \mathrm{dist}_G(u, v) \le k} H_u, \qquad (R^{(k)})^{+k}_v := \{y \in V : \exists x \in R^{(k)}_v,\ \mathrm{dist}_G(x, y) \le k\}.$$

**Theorem (`galoisResidualK_expandK_qfree`, proved in Lean):** For every `q ≥ 1`, every `k` with `k + 1 ≤ q`, and every `QFree(q)` supergraph `H ⊇ G`, the digraph `(G^k \ H)^{+k}` is `QFree(q)`.

*Proof sketch:* Any directed closed walk `v_0 → v_1 → ⋯ → v_{m-1} → v_0` (`1 ≤ m ≤ q`) in `(R^{(k)})^{+k}` yields witnesses `x_i ∈ R^{(k)}_{v_i}` with `ReachLe G k (x_i) (v_{i+1})`. By definition of `R^{(k)}_{v_{i+1}}`, `x_{i+1} ∈ H_{x_i}`, forming a reflexive `m`-cycle in `H`. Since `H` is `QFree(q)`, all `x_i` collapse to a single vertex `u` (`all_eq_of_refl_cycle_qFree`). Then for every `i`, `u ∈ R^{(k)}_{v_i} ⊆ H_{v_i}` and `ReachLe H k u (v_i)`; if `v_i ≠ u`, concatenating `u →_H^{\le k} v_i →_H u` creates a directed cycle of length `≤ k + 1 ≤ q` in `H`, impossible. Hence `v_0 = u = v_1`, contradicting looplessness. ∎

**Corollary (`galoisResidual_expand_mem_extQ`, proved in Lean):** At `k = 1`, `v ∈ R_v` holds automatically from `G ⊆ H`, so for **every** `q ≥ 2`, `H ↦ (G \ H)^+` is an endomorphism of `Ext_q(G) = {H ⊇ G : QFree H q}`.

### 2.2 Exact `k ≥ 2` Supergraph Separation

Why does `Ext_q(G)` endomorphism require `k = 1` (unless `G^{\le k} ⊆ H`)? On `G = H = C_4` (`0 → 1 → 2 → 3 → 0`), `q = 3`, `k = 2`:
- `N_G^{-(\le 2)}[2] = {0, 1, 2}`, while `H_0 = {0, 1}`, `H_1 = {1, 2}`, `H_2 = {2, 3}`, so `R^{(2)}_2 = H_0 ∩ H_1 ∩ H_2 = ∅` (and by symmetry `R^{(2)}_v = ∅` for all `v`). Thus `(R^{(2)})^{+2}` is empty and fails to contain `G`.
- Artificially forcing reflexivity `R̃^{(2)}_v = {v} ∪ R^{(2)}_v = {v}` makes `(R̃^{(2)})^{+2} = G^{\le 2}`, which contains the 2-cycle `0 → 2 → 0`, destroying `QFree(3)`.

### 2.3 Exhaustive Threshold & Minimal Obstructions to `Φ_1(G \ H) ≤ Φ_1(H)` on `Ext_3(G)`

| Regime | Vertices `n` | Strongly Connected? | Witness & Exact Values | Key Phenomenon |
|---|---:|---|---|---|
| `C_4, C_5, C_6, C_7(1,2)` | `4..7` | Yes | `\|Ext_3\| = 1, 11, 243, 1`; `0` failures | `Φ_1(R) ≤ Φ_1(H)` holds on all maximal & minimal `Ext_3` |
| All SC `QFree(3)` on `n ≤ 5` | `4, 5` | Yes | Exhaustive: `C_4`, `C_5`, and all `16` SC `C_4`-supergraphs (`32` extensions) | **0 failures** on maximal or `Φ_1`-minimal `Ext_3` |
| Minimal non-SC maximal fail (`G_5, H_5`) | `5` | No | `Φ_1(H_5) = 2 < 3 = Φ_1(G_5 \ H_5)` | First maximal `Ext_3` violation |
| **Minimal SC maximal + global-min fail (`G_6, H_6`)** | **`6`** | **Yes** | `\|Ext_3\| = 15`, `min Φ_1 = 8`, `Φ_1(H_6) = 8 < 9 = Φ_1(R_6)` | **`B_R ∩ (B_H ∪ B_H^op) = ∅`**; all 4 missing pairs `C_4`-antipodal |
| **Universal tie-breaking obstruction (`G_7`)** | **`7`** | **Yes** | `\|Ext_3\| = 44`, `min Φ_1 = 10`, **17 / 17** minimizers have `Φ_1(R) ∈ {11, 12}` | No tie-breaking rule on global `Φ_1`-minimizers rescues `Φ_1(R) ≤ Φ_1(H)` |

#### Explicit Witness `G_6, H_6` (`n = 6`, Strongly Connected, Maximal & Global `Φ_1`-Minimizer)
- `G_6` (8 arcs): `(0,1), (1,5), (2,0), (2,3), (3,1), (4,2), (5,2), (5,4)`.
- `H_6` (11 arcs): `G_6 ∪ {(0,3), (4,0), (4,3)}`.
- Sets and expansions:
  - `H_v`: `{0,1,3}, {1,5}, {0,2,3}, {1,3}, {0,2,3,4}, {2,4,5}` with `b_1 = (1, 2, 1, 1, 1, 2)`, sum **`Φ_1(H_6) = 8`**.
  - `R_v`: `{0,3}, {1}, {2}, {3}, {2,4}, {5}` with `b_1 = (1, 1, 2, 1, 2, 2)`, sum **`Φ_1(R_6) = 9`**.
  - `B_R = {(0,1), (1,5), (2,0), (2,3), (3,1), (4,0), (4,3), (5,2), (5,4)}` (size 9).
  - `B_H = {(0,5), (1,2), (1,4), (2,1), (3,5), (4,1), (5,0), (5,3)}` (size 8).
  - **`B_R ∩ (B_H ∪ B_H^op) = ∅`!**

#### Exact Structural Cause: The `C_4`-Antipodal Doubly-Blocked Obstruction
In `Ext_2(G)` (oriented graphs), every non-adjacent pair `{v, y}` can be oriented in either direction, so maximal elements are **tournaments** (`Lemma 2` base case) and every `z` can absorb `U → z` or `z → S` (`Hall` induction step).

In `Ext_3(G)` (`QFree(3)` graphs), a non-adjacent pair `{u, v}` is **doubly blocked** whenever `H` contains both a 2-path `u → a → v` (forbidding `v → u`) and a 2-path `v → b → u` (forbidding `u → v`) — i.e., `{u, v}` are **antipodal vertices of a directed 4-cycle** `u → a → v → b → u`. In `H_6`, all four missing pairs are `C_4`-antipodal:
- `{0, 5}` on `0 → 1 → 5 → 2 → 0`;
- `{1, 2}` on `1 → 5 → 2 → 0 → 1`;
- `{1, 4}` on `1 → 5 → 4 → 0 → 1`;
- `{3, 5}` on `3 → 1 → 5 → 2 → 3`.

This kills **both** pillars of the `q = 2` proof simultaneously:
1. **Base case (`Lemma 2`) breakdown:** When `(v, y) ∈ B_R` has `v →_H y` (e.g., `(0, 1) ∈ B_R` in `H_6`), we find an in-neighbor `u ∈ N_G^-(v)` with `y ∉ H_u` (`u = 2`, since `2 →_G 0` and `1 ∉ H_2`). In a tournament, `y ∉ H_u` forces `y →_H u`, yielding `(y, v) ∈ B_H`. In `H_6`, `1 →_H 2` is **forbidden by the 2-path `2 → 0 → 1`**, so `(1, 0) ∉ B_H`! Every one of the 9 pairs in `B_R` fails the tournament injection at one of these four `C_4`-antipodal pairs.
2. **Downward induction breakdown:** Even on non-maximal `H ∈ Ext_3(G)`, orienting `U → z` fails whenever some `u ∈ U` has a 2-path `z → w → u`, and `H_z ∪ S` in Hall's condition fails to remain `QFree(3)` whenever some `s ∈ S` has a 2-path `s → w → z`.

#### Higher-Shell Potentials (`b_2` vs. `b_{12}`)
- **`b_2(X) = |X^{+2} \ X^+|$ is NOT submodular:** Already on the 3-vertex directed path `P_3 = (0 → 1 → 2)` (acyclic, hence `QFree(3)`), with `X = {0, 1}` and `Y = {0, 2}`:
  $$b_2(X \cap Y) + b_2(X \cup Y) = b_2(\{0\}) + b_2(\{0,1,2\}) = 1 + 0 = 1 > 0 + 0 = b_2(X) + b_2(Y).$$
- **`b_{12}(X) = |X^{+2} \ X|$ IS submodular** for all digraphs (`weightedReachBoundary_submodular` at `k = 2`), because `X^{+2} = reachBall G 2 X` is monotone and union-preserving (`b_{12}` is simply `b_1` of the 2-step reachability digraph `G^{\le 2}`). However, `Φ_{12}(G \ H) ≤ Φ_{12}(H)` **still fails** on maximal `Ext_3(G)` already at `n = 5` (`G = {(0,3), (1,0)}`, `H = {(0,3), (1,0), (1,4), (2,1), (3,2), (4,0), (4,3)}`: `Φ_{12}(H) = 3 < 4 = Φ_{12}(R)`).

---

## Section 3: All-`q` Weighted Seacrest–DATG Reduction (`SNC(q) ⇒ CH(q)`)

Define the **`q`-th Neighborhood Conjecture `SNC(q)`** (weighted form, for `q ≥ 2` and `w : V → ℕ`) on `QFree(q)` digraphs:
$$\exists v \in V,\quad w\bigl(B_q^+(v) \setminus B_1^+(v)\bigr) \ge (q - 1)\,w\bigl(N_G^+(v)\bigr).$$
Since `{v}`, `N_G^+(v)`, and `B_q^+(v) \ B_1^+(v)` are pairwise disjoint subsets of `V`, unweighted `SNC(q)` gives `1 + q · d^+(v) ≤ n`, i.e., `d^+(v) ≤ (n - 1)/q < n/q` — **strictly implying Caccetta–Häggkvist `CH(q)`**! At `q = 2`, `SNC(2)` is exactly Seymour's Second Neighborhood Conjecture.

**Theorem (`allQ_weighted_shell_contraction`, proved in Lean for ALL `q ≥ 2` and ALL `w : V → ℕ`):**
If there exists a finite nonempty `QFree(q)` counterexample to weighted `SNC(q)`, then there exists a strongly connected (positive-indegree) `QFree(q)` digraph `G` on `Fin n` (`0 < n`) and weight `w : Fin n → ℕ` such that **every** nonempty proper subset `S ⊆ Fin n` satisfies
$$w\bigl(S^{+q} \setminus S^+\bigr) < (q - 1)\,w\bigl(S^+ \setminus S\bigr).$$

*Why the entire Seacrest–OAI arc-deletion engine lifts cleanly to ALL `q ≥ 2`:*
1. Arc deletion `(S → E \ T)` trivially preserves `QFree(q)` (deleting arcs never creates cycles).
2. A vertex `v` that becomes good in `G'` (`w(B_q^{+, G'}(v) \ B_1^{+, G'}(v)) ≥ (q - 1) w(N_{G'}^+(v))`) must still lose an out-neighbor (else `B_1^{+, G'}(v) = B_1^{+, G}(v)` and `B_q^{+, G'}(v) ⊆ B_q^{+, G}(v)`), forcing `v ∈ S` and nonempty `Q = N_G^+(v) ∩ (E \ T)`.
3. The positive-step image `F_{q-1}(X) = {y : ∃ x ∈ X, 1 ≤ dist_G(x, y) ≤ q - 1}` is additive under union (`F_{q-1}(T ∪ Q) = F_{q-1}(T) ∪ F_{q-1}(Q)`). Every `G'`-walk of length `1 ≤ m ≤ q` starting in `S` ends in `I ∪ T ∪ F_{q-1}(T)`, and `QFree(q)` forbids `v ∈ F_{q-1}(Q)` (which would create a cycle of length `≤ q` through `v → q_0 ∈ Q`).
4. Thus `g_{q, w}(T) = w(F_{q-1}(T) \ (I ∪ T))` satisfies `g_{q, w}(T ∪ Q) < g_{q, w}(T) + (q - 1) w(Q)`, and greedy augmentation yields `w(S^{+q} \ S^+) ≤ g_{q, w}(E) < (q - 1) w(E)`.

Computational verification (`verify_neon21.py` Block 4) confirms that `SNC(3)` is **exact and tight** (`max_v (|N^2| + |N^3| - 2|N^1|) = 0`) on `C_4`, `C_5`, `C_7(1,2)`, `C_{10}(1,2,3)`, and `C_4[TT_2]`, with `0` violations across 68 sink-free `QFree(3)` digraphs on `n ∈ [5..9]`.

**Sharp DATG Diagnosis for `CH(q)` (`q ≥ 3`):** Both the **Seacrest–DATG reduction** (`allQ_weighted_shell_contraction`) and the **Left-Galois residual endomorphism** (`galoisResidual_expand_mem_extQ`) lift unconditionally to **all `q ≥ 2`**. The **sole** barrier to resolving `SNC(q)` (and hence `CH(q)`) via this Rosetta Stone is replacing the `q = 2` saturation-contraction inequality `Φ_w(G \ H) ≤ Φ_w(H)` with a `C_4`-antipodal-aware potential (or alternative functional) that survives doubly-blocked non-edges in maximal `Ext_q(G)`.

---

## Section 4: `ES-QK` (`q = 2` Sibling) Exact Sign-Inversion & Decoupling Analysis

### 4.1 Exact Sign-Inversion Theorem (`halfWeight_ge_half_iff_boundary_contraction`)

For any finite loopless digraph `D` and any absorbing quasi-kernel `Q` of `D` (`D.IsIndep Q` and `B_D(B_D(Q)) = V`), `V` partitions disjointly into `Q ⊔ I_D(Q) ⊔ (V \ B_D(Q))`. Passing to `G = D.op` (so `outBoundary G Q = I_D(Q)` and `outBoundary G (closedOut G Q) = V \ B_D(Q)`), we proved in Lean (`DATG/Targets/SNC.lean` lines 2299–2324):
$$\tfrac{1}{2} \sum_{v \in V} f(v) \le \underbrace{\sum_{u \in I_D(Q)} f(u) + \tfrac{1}{2} \sum_{u \in Q} f(u)}_{h_f(Q)} \iff \underbrace{\sum_{y \in \partial^+_{D^{\mathrm{op}}}(Q^+)} f(y)}_{b_{D^{\mathrm{op}}, f}(Q^+)} \le \underbrace{\sum_{y \in \partial^+_{D^{\mathrm{op}}} Q} f(y)}_{b_{D^{\mathrm{op}}, f}(Q)}.$$

### 4.2 Side-by-Side Comparison: Weighted SNC vs. `ES-QK` vs. `SNC(q)` / `CH(q)`

| Conjecture / Theorem | Ambient Class | Target Object | Boundary Inequality (in `G` or `D.op`) | Seacrest Deletion? | Galois-Residual `Φ_w(R) ≤ Φ_w(H)`? |
|---|---|---|---|---|---|
| **Weighted SNC** (`SNC(2)`) | Oriented (`QFree(2)`) | Singleton `{v}` | **Expansion:** `b_w({v}^+) ≥ b_w({v})` | **Yes** (Proved in Lean) | **Yes** (Proved in Lean) |
| **`SNC(q) ⇒ CH(q)` (`q ≥ 3`)** | `QFree(q)` | Singleton `{v}` | **Expansion:** `w(B_q^+(v)\B_1^+(v)) ≥ (q-1) b_w({v})` | **Yes** (Proved in Lean) | **Blocked** (`C_4`-antipodal wall at `n = 6, 7`) |
| **`ES-QK` (`γ_cov^{(1/2)} ≥ 1/2`)** | Oriented / Loopless (`q = 2`) | Independent absorbing `Q` (`Q^{++} = V`) | **Contraction:** `b_w(Q^+) ≤ b_w(Q)` | **No** (Wrong sign; deletion shrinks `I_D(Q)` and breaks `Q^{++}=V`; addition breaks `IsIndep Q`) | **No** (Opposite sign & `R_v` is neither independent nor absorbing; `q_2` non-monotone) |

### 4.3 Concrete Decoupling Witnesses (`verify_neon21.py` Block 6)

1. **Anti-Seymour Unique Minimum Out-Quasi-Kernel (`n = 7`):**
   On the strongly connected oriented graph `G_es` with 11 arcs
   `{(0,1), (1,2), (2,3), (3,4), (3,6), (4,5), (5,0), (5,1), (5,3), (5,6), (6,0)}`:
   - The Seymour vertices of `G_es` are `{0, 1, 2, 3, 4, 6}` (6 of 7 vertices!).
   - Vertex `5` is **strictly anti-Seymour**: `|N^+(5)| = |{0,1,3,6}| = 4 > 2 = |{2,4}| = |N^{++}(5)|`.
   - Yet `{5}` is the **unique** minimum out-quasi-kernel of `G_es` (`q_2(G_es.op) = 1`, out-king!), achieving half-credit `h_1({5}) = 4 + 1/2 = 9/2 > 7/2 = n/2` precisely *because* `{5}` strongly **contracts** (`b({5}^+) = 2 < 4 = b({5})`).
2. **Bidirectional Non-Monotonicity of `q_2` under `H ↦ (G \ H)^+` (`n = 7`):**
   - **Strict increase (`2 → 3`):** `G = C_7`, `H = C_7 ∪ {(0, 5)}` gives `q_2(H) = 2 < 3 = q_2((G \ H)^+)`.
   - **Strict decrease (`2 → 1`):** `G = H = {(0,1),(1,2),(1,3),(2,3),(3,4),(4,5),(5,6),(6,0),(6,1),(6,4)}` gives `q_2(H) = 2 > 1 = q_2((G \ H)^+)`.

---

## Section 5: Independent Verification Ledger

All formal and computational checks passed with zero errors, zero warnings, zero floats, and zero custom axioms:

1. **Lean 4.35 Typecheck (`-DwarningAsError=true`):**
   ```text
   wsl.exe -d Ubuntu -- bash -lc "bash /mnt/c/Users/briel/code/datg/tools/check_lean_wsl.sh DATG/Targets/SNC.lean"
   [DATG Lean Check] PASS: DATG/Targets/SNC.lean (0 warnings, exit 0)
   ```
2. **Independent Lean 4.35 Kernel Axiom Audit:**
   ```text
   wsl.exe -d Ubuntu -- bash -lc "python3 /mnt/c/Users/briel/code/datg/tools/audit_file_axioms.py /mnt/c/Users/briel/code/datg/DATG/Targets/SNC.lean DATG.Targets.SNC"
   [KERNEL AXIOM AUDIT] prefix=DATG.Targets.SNC. thms=75 used=[propext, Classical.choice, Quot.sound] bad=0
   ```
3. **Pure-Stdlib Zero-Float AST & Runtime Audit:**
   ```text
   python -B C:\Users\briel\code\datg\tools\audit_zero_float.py C:\Users\briel\code\datg\studies\targets\snc\neon21_galois_residual_lift\verify_neon21.py
   [AST PASS] verify_neon21.py (6339 AST nodes, 0 floats, 0 `/`, stdlib-only)
   [RUN PASS] verify_neon21.py (exit 0, 0 warnings, 0 __pycache__)
   ```
