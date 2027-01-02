#!/usr/bin/env python3
"""M2-RED Phase 3: JOINT-GRAPH + FRACTIONAL-z CP-SAT (Zero Bilinearity!) + Deep Dissection of (M_single) Violators.

GRANDMASTER IDEA:
When we fix a weight vector w = [w_0, ..., w_{n-1}] (uniform, two-tier, three-tier, geometric, extreme)
and let BOTH the C_3-free graph A AND the K-level fractional vector z in {0, 1/K, ..., 1}^S be CP-SAT
decision variables:
  - ZERO bilinear products (w_j are constants!)
  - ZERO big-M relaxation weakness (native `only_enforce_if`)
  - Searches the ENTIRE space of ALL C_3-free digraphs on n vertices + ALL K-level fractional z!

Runs:
1. Pure Boolean Joint-Graph CP-SAT for UNIFORM-WEIGHT (M_single) on n = 5, 6, 7, 8, 9, 10!
   (Can ANY C_3-free digraph have |N_i| > max_matching(S_i -> T_i) for ALL i at w = (1,...,1)?!)
2. Joint-Graph + Fractional-z CP-SAT for FULL STATEMENT (M) on n = 6, 7, 8, 9 across diverse fixed
   weight profiles (uniform, 2-tier, 3-tier, geometric, Fibonacci, extreme) at K = 2, 3, 4!
3. Deep exact Fraction dissection of ALL verified (M_single) counterexamples found in Phase 1
   (especially G6_bip and vertex-transitive N_3 = C_{11}(1,2,4)!) — showing exact dual p*,
   exact single_max(i), and WHY full (M) survives (or breaks under mutation!).
"""

from __future__ import annotations

import json
import os
import sys
import time
from fractions import Fraction

import numpy as np
from ortools.sat.python import cp_model

sys.path.insert(0, "cloud_ch_closure/scripts")
from mission2_adaptive_b import (
    build_shells,
    exact_verify_payoff,
    is_c3_free,
    is_strongly_connected,
    solve_z_given_w,
)
from m2_red_phase1_single_and_exact_bilevel import exact_verify_m_single


def joint_graph_cpsat(
    n: int,
    w_vec: list[int],
    K: int = 2,
    single_mode: bool = False,
    time_limit: float = 12.0,
    workers: int = 4,
):
    """EXACT CP-SAT searching simultaneously over ALL C_3-free digraphs A on n vertices
    AND ALL z in {0, 1/K, ..., 1}^S for fixed integer weight vector w_vec > 0!
    If single_mode=True, solves (M_single) (K=1, local Gamma only).
    If single_mode=False, solves FULL Statement (M) with full cross-coupled Gamma!
    Returns (status_name, adj, z_dict_or_list).
    """
    assert len(w_vec) == n
    model = cp_model.CpModel()

    # 1. Adjacency a[i][j] in {0, 1} for i != j
    a = [[None] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i != j:
                a[i][j] = model.new_bool_var(f"a_{i}_{j}")

    # No digons: a[i][j] + a[j][i] <= 1
    for i in range(n):
        for j in range(i + 1, n):
            model.add(a[i][j] + a[j][i] <= 1)

    # No directed 3-cycles: a[i][j] + a[j][k] + a[k][i] <= 2
    for i in range(n):
        for j in range(n):
            if j == i:
                continue
            for k in range(n):
                if k == i or k == j:
                    continue
                if i < j and i < k:
                    model.add(a[i][j] + a[j][k] + a[k][i] <= 2)

    # Every vertex must have outdeg >= 1 (else payoff_i <= 0 trivially)
    for i in range(n):
        model.add(sum(a[i][j] for j in range(n) if j != i) >= 1)

    # 2. Exact shell S[i][j]: j in S_i <=> (i != j) & not a[i][j] & exists u: a[i][u] & a[u][j]
    s = [[None] * n for _ in range(n)]
    reach2 = [[None] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            r2 = model.new_bool_var(f"r2_{i}_{j}")
            reach2[i][j] = r2
            p2_list = []
            for u in range(n):
                if u == i or u == j:
                    continue
                p2 = model.new_bool_var(f"p2_{i}_{u}_{j}")
                model.add_bool_and([a[i][u], a[u][j]]).only_enforce_if(p2)
                model.add_bool_or([a[i][u].negated(), a[u][j].negated()]).only_enforce_if(p2.negated())
                p2_list.append(p2)
            model.add_max_equality(r2, p2_list)

            sv = model.new_bool_var(f"s_{i}_{j}")
            s[i][j] = sv
            # sv <=> r2 AND NOT a[i][j]
            model.add_bool_and([r2, a[i][j].negated()]).only_enforce_if(sv)
            model.add_bool_or([r2.negated(), a[i][j]]).only_enforce_if(sv.negated())

    # 3. Exact shell T[i][k]: k in T_i <=> (i != k) & not a[i][k] & not s[i][k] & exists j: s[i][j] & a[j][k]
    t = [[None] * n for _ in range(n)]
    for i in range(n):
        for k in range(n):
            if i == k:
                continue
            r3 = model.new_bool_var(f"r3_{i}_{k}")
            p3_list = []
            for j in range(n):
                if j == i or j == k:
                    continue
                p3 = model.new_bool_var(f"p3_{i}_{j}_{k}")
                model.add_bool_and([s[i][j], a[j][k]]).only_enforce_if(p3)
                model.add_bool_or([s[i][j].negated(), a[j][k].negated()]).only_enforce_if(p3.negated())
                p3_list.append(p3)
            model.add_max_equality(r3, p3_list)

            tv = model.new_bool_var(f"t_{i}_{k}")
            t[i][k] = tv
            model.add_bool_and([r3, a[i][k].negated(), s[i][k].negated()]).only_enforce_if(tv)
            model.add_bool_or([r3.negated(), a[i][k], s[i][k]]).only_enforce_if(tv.negated())

    # 4. Fractional z[i][j] in {0..K} (0 whenever s[i][j] == 0) and epigraph y[i][k] in {0..K}
    z = [[None] * n for _ in range(n)]
    y = [[None] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            zv = model.new_int_var(0, K, f"z_{i}_{j}")
            model.add(zv == 0).only_enforce_if(s[i][j].negated())
            z[i][j] = zv
            yv = model.new_int_var(0, K, f"y_{i}_{j}")
            model.add(yv == 0).only_enforce_if(t[i][j].negated())
            y[i][j] = yv

    # Epigraph constraints:
    # (a) Local left-split: if t[i][k] & s[i][j] & a[j][k] => y[i][k] >= z[i][j]
    for i in range(n):
        for k in range(n):
            if i == k:
                continue
            for j in range(n):
                if j == i or j == k:
                    continue
                model.add(y[i][k] >= z[i][j]).only_enforce_if([t[i][k], s[i][j], a[j][k]])
                if not single_mode:
                    # (b) Cross-coupled right-split: if t[i][k] & a[i][j] & s[j][k] => y[i][k] >= z[j][k]
                    model.add(y[i][k] >= z[j][k]).only_enforce_if([t[i][k], a[i][j], s[j][k]])

    # 5. Payoff condition for ALL i:
    #    K * sum_j w_j a[i][j] - K * sum_j w_j s[i][j] + sum_j w_j z[i][j] - sum_k w_k y[i][k] >= 1
    for i in range(n):
        expr = (
            sum(K * w_vec[j] * a[i][j] for j in range(n) if j != i)
            - sum(K * w_vec[j] * s[i][j] for j in range(n) if j != i)
            + sum(w_vec[j] * z[i][j] for j in range(n) if j != i)
            - sum(w_vec[k] * y[i][k] for k in range(n) if k != i)
        )
        model.add(expr >= 1)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = workers
    status = solver.solve(model)
    st_name = solver.status_name(status)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        adj = [[0] * n for _ in range(n)]
        for i in range(n):
            for j in range(n):
                if i != j and solver.value(a[i][j]) == 1:
                    adj[i][j] = 1
        N, S_sh, T_sh, S_edges, edge_idx, Gamma = build_shells(adj)
        z_fracs = [Fraction(solver.value(z[i][j]), K) for (i, j) in S_edges]
        return "HIT", adj, z_fracs
    return st_name, None, None


def dissect_phase1_violators():
    path = "cloud_ch_closure/scripts/m2_red_phase1_results.json"
    if not os.path.exists(path):
        print("  (Phase 1 JSON not ready yet; skipping dissection)", flush=True)
        return
    with open(path) as f:
        data = json.load(f)
    viols = data.get("m_single_violators", [])
    print(f"\n[PART 3] Exact Dissection of {len(viols)} Verified (M_single) Violators from Phase 1:", flush=True)
    for item in viols:
        name = item["name"]
        adj = item["adj"]
        n = item["n"]
        w_int = item["w"]
        U_sets = [set(u) for u in item["U"]]
        wf = [Fraction(x) for x in w_int]
        mn, mgs = exact_verify_m_single(adj, wf, U_sets)
        N, S, T, S_edges, edge_idx, Gamma = build_shells(adj)
        w_np = np.array(w_int, dtype=float)
        w_np /= w_np.sum()
        mu, z_opt, p_opt = solve_z_given_w(n, N, S, T, S_edges, edge_idx, Gamma, w_np)
        supp_sz = sum(1 for x in p_opt if x > 1e-5) if p_opt is not None else -1
        # Compute single_max normalized by sum(w)
        norm_ms = float(mn) / sum(w_int)
        print(
            f"  {name:24s} (n={n:2d}): w_range=[{min(w_int)},{max(w_int)}] | "
            f"min_single_max=+{mn} (norm=+{norm_ms:.4f}) | Full (M) mu={mu:+.5f} | |supp(p*)|={supp_sz}/{n}",
            flush=True,
        )
        if "N3" in name or "G6" in name or "Bip_K33" in name or "D7" in name:
            print(f"    w = {w_int}", flush=True)
            print(f"    p* = {[round(float(x), 4) for x in p_opt]}", flush=True)
            print(f"    |U_i|/|S_i| = {[f'{len(U_sets[i])}/{len(S[i])}' for i in range(n)]}", flush=True)


def main():
    t0 = time.time()
    print("=" * 80, flush=True)
    print("M2-RED PHASE 3: JOINT-GRAPH + FRACTIONAL-z CP-SAT (ZERO BILINEARITY!)", flush=True)
    print("=" * 80, flush=True)

    # 1. Pure Boolean Joint-Graph CP-SAT for UNIFORM-WEIGHT (M_single)!
    print("\n[PART 1] Joint-Graph CP-SAT for UNIFORM-WEIGHT (M_single) (w = [1,...,1]):", flush=True)
    unif_hits = []
    for n in [5, 6, 7, 8, 9, 10]:
        t1 = time.time()
        st, adj, zf = joint_graph_cpsat(n, [1] * n, K=1, single_mode=True, time_limit=15.0, workers=4)
        print(f"  Uniform (M_single) n={n:2d} ({time.time()-t1:.2f}s): {st}", flush=True)
        if st == "HIT":
            N, S, T, S_edges, _, _ = build_shells(adj)
            Us = [set() for _ in range(n)]
            for idx, (i, j) in enumerate(S_edges):
                if zf[idx] == 1:
                    Us[i].add(j)
            mn, mgs = exact_verify_m_single(adj, [Fraction(1)] * n, Us)
            print(f"    *** UNIFORM (M_single) COUNTEREXAMPLE AT n={n}! exact min_margin = +{mn}, SC={is_strongly_connected(adj)} ***", flush=True)
            print(f"    adj = {adj}", flush=True)
            print(f"    margins = {[int(x) for x in mgs]}", flush=True)
            # Test full (M) on it immediately!
            w_np = np.ones(n) / n
            mu, z_opt, p_opt = solve_z_given_w(n, N, S, T, S_edges, {e: k for k, e in enumerate(S_edges)}, build_shells(adj)[5], w_np)
            print(f"    Full (M) at uniform w: mu = {mu:+.6f}, p* = {[round(float(x), 4) for x in p_opt]}", flush=True)
            unif_hits.append((n, adj, Us, mn, mu))
            break

    # 2. Joint-Graph + Fractional-z CP-SAT for FULL STATEMENT (M) across diverse weight profiles!
    print("\n[PART 2] Joint-Graph + Fractional-z CP-SAT for FULL STATEMENT (M) (Zero Bilinearity!):", flush=True)
    profiles = [
        (6, "unif6", [1, 1, 1, 1, 1, 1], 2),
        (6, "unif6_K3", [1, 1, 1, 1, 1, 1], 3),
        (6, "2tier_3_1", [3, 3, 3, 1, 1, 1], 2),
        (6, "2tier_10_1", [10, 10, 10, 1, 1, 1], 2),
        (6, "3tier_9_3_1", [9, 9, 3, 3, 1, 1], 2),
        (6, "geom6", [1, 2, 4, 8, 16, 32], 2),
        (7, "unif7", [1] * 7, 2),
        (7, "2tier7_5_1", [5, 5, 5, 5, 1, 1, 1], 2),
        (7, "3tier7", [25, 25, 5, 5, 5, 1, 1], 2),
        (7, "fib7", [1, 2, 3, 5, 8, 13, 21], 2),
        (8, "unif8", [1] * 8, 2),
        (8, "2tier8_4_1", [4, 4, 4, 4, 1, 1, 1, 1], 2),
        (8, "3tier8", [16, 16, 4, 4, 4, 1, 1, 1], 2),
        (8, "geom8", [1, 2, 4, 8, 16, 32, 64, 128], 2),
        (9, "unif9", [1] * 9, 2),
        (9, "3tier9", [9, 9, 9, 3, 3, 3, 1, 1, 1], 2),
    ]
    full_hits = []
    for n, pname, wv, K in profiles:
        t1 = time.time()
        st, adj, zf = joint_graph_cpsat(n, wv, K=K, single_mode=False, time_limit=10.0, workers=4)
        print(f"  Full (M) Joint-CP-SAT n={n} {pname:12s} K={K} ({time.time()-t1:.2f}s): {st}", flush=True)
        if st == "HIT":
            mn, pays = exact_verify_payoff(adj, [Fraction(x) for x in wv], zf)
            print(f"    *** EXACT FULL (M) COUNTEREXAMPLE!! n={n}, profile={pname}, min_payoff={mn} ***", flush=True)
            print(f"    adj = {adj}", flush=True)
            print(f"    w   = {wv}", flush=True)
            print(f"    z   = {[str(x) for x in zf]}", flush=True)
            full_hits.append((n, pname, K, adj, wv, [str(x) for x in zf], str(mn)))
            break

    # 3. Dissect Phase 1 violators
    dissect_phase1_violators()

    print(f"\nPhase 3 DONE in {time.time()-t0:.1f}s: unif_M_single_hits={len(unif_hits)}, FULL_M_HITS={len(full_hits)}", flush=True)
    with open("cloud_ch_closure/scripts/m2_red_phase3_results.json", "w") as f:
        json.dump(
            {
                "unif_msingle_hits": [
                    {"n": h[0], "adj": h[1], "U": [sorted(list(s)) for s in h[2]], "min_margin": str(h[3]), "full_m_mu": float(h[4])}
                    for h in unif_hits
                ],
                "full_m_hits": full_hits,
            },
            f,
            indent=2,
        )


if __name__ == "__main__":
    main()
