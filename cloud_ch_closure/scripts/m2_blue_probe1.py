#!/usr/bin/env python3
"""M2-BLUE Probe 1 (Fast): Single-vertex minimax (Dirac delta p=e_i), Type-1/Type-2 flow split,
and Exact Dual LP (p*, f*) anatomy for Eq. (12) Statement (M).
"""

from __future__ import annotations

import collections
import math
import random
import time

import numpy as np
from scipy.optimize import linprog

from mission2_adaptive_b import (
    build_shells,
    circulant,
    enumerate_c3_free_n,
    is_c3_free,
    is_strongly_connected,
    lex_blowup,
    random_c3_free_subset,
)


def maxflow_bipartite(Si: list[int], Ti: list[int], N, w: np.ndarray) -> float:
    """Exact max-flow from Si (capacities w_j) to Ti (capacities w_k) along edges j->k."""
    if not Si or not Ti:
        return 0.0
    ns = len(Si)
    nt = len(Ti)
    src = 0
    snk = ns + nt + 1
    V = snk + 1
    cap = [{} for _ in range(V)]

    def add_edge(u, v, c):
        cap[u][v] = cap[u].get(v, 0.0) + c
        cap[v].setdefault(u, 0.0)

    INF = 1e18
    for idx, j in enumerate(Si):
        add_edge(src, 1 + idx, float(w[j]))
    for idx, k in enumerate(Ti):
        add_edge(1 + ns + idx, snk, float(w[k]))
    for i_idx, j in enumerate(Si):
        Nj = N[j]
        for k_idx, k in enumerate(Ti):
            if k in Nj:
                add_edge(1 + i_idx, 1 + ns + k_idx, INF)

    flow = 0.0
    while True:
        parent = [-1] * V
        parent[src] = src
        q = collections.deque([src])
        while q and parent[snk] == -1:
            u = q.popleft()
            for v, c in cap[u].items():
                if parent[v] == -1 and c > 1e-13:
                    parent[v] = u
                    if v == snk:
                        break
                    q.append(v)
        if parent[snk] == -1:
            break
        aug = INF
        v = snk
        while v != src:
            u = parent[v]
            if cap[u][v] < aug:
                aug = cap[u][v]
            v = u
        flow += aug
        v = snk
        while v != src:
            u = parent[v]
            cap[u][v] -= aug
            cap[v][u] += aug
            v = u
    return flow


def min_single_max(n: int, N, S, T, w: np.ndarray):
    vals = []
    for i in range(n):
        mf = maxflow_bipartite(sorted(S[i]), sorted(T[i]), N, w)
        vals.append(float(sum(w[j] for j in N[i])) - mf)
    return min(vals), vals


def max_min_single_max_over_w(adj, rng: random.Random, n_trials: int = 40):
    """Search over w > 0 for min_i single_max(i; w) > 0."""
    n = len(adj)
    N, S, T, _, _, _ = build_shells(adj)
    best_val = -1e9
    best_w = None

    # 1. Try unit weights and several random weights
    for trial in range(n_trials):
        if trial == 0:
            w = np.ones(n) / n
        elif trial <= 12:
            # LP-driven: pick U_i subset S_i for each i and solve for w
            C = np.zeros((n, n))
            for i in range(n):
                Si = list(S[i])
                if trial == 1:
                    Ui = set() if len(S[i]) <= len(T[i]) else set(Si)
                elif trial == 2:
                    # Pick all isolated vertices in S_i + those with smallest T-degree
                    Ui = {j for j in Si if len(N[j] & T[i]) <= 1}
                else:
                    p_in = rng.choice([0.0, 0.3, 0.5, 0.7, 1.0])
                    Ui = {j for j in Si if rng.random() < p_in}
                S_rem = S[i] - Ui
                T_cov = set()
                for u in Ui:
                    T_cov.update(N[u] & T[i])
                for j in N[i]:
                    C[i, j] += 1.0
                for j in S_rem:
                    C[i, j] -= 1.0
                for k in T_cov:
                    C[i, k] -= 1.0
            c = np.zeros(1 + n)
            c[0] = -1.0
            A_ub = np.zeros((n, 1 + n))
            A_ub[:, 0] = 1.0
            A_ub[:, 1:] = -C
            A_eq = np.zeros((1, 1 + n))
            A_eq[0, 1:] = 1.0
            res = linprog(c, A_ub=A_ub, b_ub=np.zeros(n), A_eq=A_eq, b_eq=np.array([1.0]),
                          bounds=[(None, None)] + [(1e-5, 1.0)] * n, method="highs")
            if not res.success:
                continue
            w = res.x[1:]
        else:
            w = np.array([math.exp(rng.uniform(-3.0, 3.0)) for _ in range(n)])
            w /= w.sum()

        val, _ = min_single_max(n, N, S, T, w)
        if val > best_val:
            best_val = val
            best_w = w.copy()
        if best_val > 1e-6:
            return best_val, best_w
    return best_val, best_w


def solve_dual_detailed(adj, w: np.ndarray, flow_mode: str = "all"):
    n = len(adj)
    N, S, T, S_edges, edge_idx, Gamma = build_shells(adj)
    m = len(S_edges)
    T_pairs = sorted(Gamma.keys())

    arcs = []
    pair_to_arcs = [[] for _ in range(len(T_pairs))]
    edge_to_arcs = [[] for _ in range(m)]
    for pidx, (i, k) in enumerate(T_pairs):
        for e in Gamma[(i, k)]:
            a, b = S_edges[e]
            atype = 1 if a == i else 2
            if flow_mode == "type1" and atype != 1:
                continue
            if flow_mode == "type2" and atype != 2:
                continue
            aidx = len(arcs)
            arcs.append((pidx, e, atype))
            pair_to_arcs[pidx].append(aidx)
            edge_to_arcs[e].append(aidx)

    na = len(arcs)
    nv = n + m + na
    c = np.zeros(nv)
    for i in range(n):
        c[i] = sum(w[j] for j in N[i]) - sum(w[j] for j in S[i])
    for e in range(m):
        c[n + e] = 1.0

    eq_rows = []
    eq_rhs = []
    r0 = np.zeros(nv)
    r0[:n] = 1.0
    eq_rows.append(r0)
    eq_rhs.append(1.0)

    for pidx, (i, k) in enumerate(T_pairs):
        if flow_mode == "alpha_half":
            a1 = [a for a in pair_to_arcs[pidx] if arcs[a][2] == 1]
            a2 = [a for a in pair_to_arcs[pidx] if arcs[a][2] == 2]
            if a1 and a2:
                for sub in (a1, a2):
                    r = np.zeros(nv)
                    r[i] = -0.5 * w[k]
                    for a in sub:
                        r[n + m + a] = 1.0
                    eq_rows.append(r)
                    eq_rhs.append(0.0)
            else:
                r = np.zeros(nv)
                r[i] = -w[k]
                for a in pair_to_arcs[pidx]:
                    r[n + m + a] = 1.0
                eq_rows.append(r)
                eq_rhs.append(0.0)
        else:
            r = np.zeros(nv)
            r[i] = -w[k]
            for a in pair_to_arcs[pidx]:
                r[n + m + a] = 1.0
            eq_rows.append(r)
            eq_rhs.append(0.0)

    ub_rows = []
    for e, (a, b) in enumerate(S_edges):
        r = np.zeros(nv)
        r[a] = w[b]
        r[n + e] = -1.0
        for aidx in edge_to_arcs[e]:
            r[n + m + aidx] = -1.0
        ub_rows.append(r)

    A_eq = np.array(eq_rows)
    b_eq = np.array(eq_rhs)
    A_ub = np.array(ub_rows) if ub_rows else None
    b_ub = np.zeros(len(ub_rows)) if ub_rows else None
    bounds = [(0.0, None)] * nv
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
    if not res.success:
        return None
    p = res.x[:n]
    u = res.x[n : n + m]
    f = res.x[n + m :]
    f1 = sum(f[a] for a in range(na) if arcs[a][2] == 1)
    f2 = sum(f[a] for a in range(na) if arcs[a][2] == 2)
    return {
        "val": float(res.fun),
        "p": p,
        "u": u,
        "f": f,
        "f1_total": float(f1),
        "f2_total": float(f2),
        "u_total": float(u.sum()),
    }


def main():
    t0 = time.time()
    rng = random.Random(20270108)
    print("=" * 80, flush=True)
    print("TEST 1: CAN min_i single_max(i; w) > 0 EVER OCCUR ON A C_3-FREE DIGRAPH?", flush=True)
    print("=" * 80, flush=True)

    g5_all = enumerate_c3_free_n(5)
    g5_sc = [g for g in g5_all if is_strongly_connected(g)]
    print(f"n=5 total C_3-free: {len(g5_all)}, strongly connected: {len(g5_sc)} ({time.time()-t0:.2f}s)", flush=True)
    pos_n5 = 0
    for idx, g in enumerate(g5_sc):
        val, w = max_min_single_max_over_w(g, rng, n_trials=25)
        if val > 1e-6:
            pos_n5 += 1
            print(f"  FOUND n=5 SC positive single_max! idx={idx} val={val:+.6f} w={np.round(w, 4)}", flush=True)
            break
    print(f"n=5 SC positive single_max found: {pos_n5} ({time.time()-t0:.2f}s)", flush=True)

    c4 = circulant(4, [1])
    c5 = circulant(5, [1])
    c7 = circulant(7, [1, 2])
    n2 = circulant(8, [1, 3])
    n3 = circulant(11, [1, 2, 4])
    t2 = [[0, 1], [0, 0]]
    t3 = [[0, 1, 1], [0, 0, 1], [0, 0, 0]]
    g6_obs = [[0] * 6 for _ in range(6)]
    for i, row in enumerate([[0, 1, 2], [1, 2, 3], [2, 3, 4], [3, 4], [4, 5], [0, 1, 5]]):
        for j in row:
            if j != i:
                g6_obs[i][j] = 1

    named = [
        ("C4", c4),
        ("C5", c5),
        ("Circ7", c7),
        ("N2", n2),
        ("N3", n3),
        ("C4[T2]", lex_blowup(c4, [t2, t2, t2, t2])),
        ("C4[T3,T2,T2,1]", lex_blowup(c4, [t3, t2, t2, [[0]]])),
        ("C5[T2,T2,1,1,1]", lex_blowup(c5, [t2, t2, [[0]], [[0]], [[0]]])),
        ("Obs6_sec7", g6_obs),
    ]
    for name, g in named:
        val, w = max_min_single_max_over_w(g, rng, n_trials=60)
        print(f"  {name:18s}: max_w min_i single_max = {val:+.6f}", flush=True)
        if val > 1e-6:
            d_all = solve_dual_detailed(g, w, "all")
            d_t1 = solve_dual_detailed(g, w, "type1")
            d_t2 = solve_dual_detailed(g, w, "type2")
            d_half = solve_dual_detailed(g, w, "alpha_half")
            print(f"      -> w = {np.round(w, 4)}", flush=True)
            print(f"      -> mu(all)={d_all['val']:+.6f} | type1={d_t1['val']:+.6f} | type2={d_t2['val']:+.6f} | half={d_half['val']:+.6f}", flush=True)

    print("\nSweeping 600 random dense C_3-free graphs on n=6..12 for min_i single_max > 0:", flush=True)
    found_examples = []
    sc_tested = 0
    for k in range(600):
        n = rng.choice([6, 7, 8, 9, 10, 11, 12])
        g = random_c3_free_subset(n, rng.uniform(0.75, 1.0), rng)
        if not is_strongly_connected(g):
            continue
        sc_tested += 1
        val, w = max_min_single_max_over_w(g, rng, n_trials=35)
        if val > 1e-6:
            found_examples.append((n, k, val, g, w))
            if len(found_examples) <= 8:
                d_all = solve_dual_detailed(g, w, "all")
                d_t1 = solve_dual_detailed(g, w, "type1")
                d_t2 = solve_dual_detailed(g, w, "type2")
                d_half = solve_dual_detailed(g, w, "alpha_half")
                N, S, T, _, _, _ = build_shells(g)
                min_ns_nt = min(max(sum(w[j] for j in N[i]) - sum(w[j] for j in S[i]),
                                    sum(w[j] for j in N[i]) - sum(w[j] for j in T[i])) for i in range(n))
                print(f"  [HIT #{len(found_examples)}] n={n} k={k}: min_single_max={val:+.6f} (min_max_NS_NT={min_ns_nt:+.6f})", flush=True)
                print(f"     mu(all)={d_all['val']:+.6f} | type1={d_t1['val']:+.6f} | type2={d_t2['val']:+.6f} | half={d_half['val']:+.6f}", flush=True)
                print(f"     all: f1={d_all['f1_total']:.4f} f2={d_all['f2_total']:.4f} supp(p*)={[(i, round(float(v),3)) for i,v in enumerate(d_all['p']) if v>1e-4]}", flush=True)
    print(f"Total hits with min_i single_max > 0: {len(found_examples)} / {sc_tested} SC graphs ({time.time()-t0:.2f}s)", flush=True)

    print("\n" + "=" * 80, flush=True)
    print("TEST 2: TYPE-1 ONLY vs TYPE-2 ONLY vs HALF vs ALL ON 28 DIVERSE INSTANCES", flush=True)
    print("=" * 80, flush=True)
    test_cases = []
    for name, g in named:
        n = len(g)
        test_cases.append((name + "_unit", g, np.ones(n) / n))
        w = np.array([rng.uniform(0.3, 5.0) for _ in range(n)])
        w /= w.sum()
        test_cases.append((name + "_randw", g, w))
    for k in range(10):
        n = rng.choice([7, 8, 9, 10])
        g = random_c3_free_subset(n, rng.uniform(0.85, 1.0), rng)
        while not is_strongly_connected(g):
            g = random_c3_free_subset(n, rng.uniform(0.85, 1.0), rng)
        w = np.array([math.exp(rng.uniform(-2.0, 2.0)) for _ in range(n)])
        w /= w.sum()
        test_cases.append((f"randSC_n{n}_{k}", g, w))

    t1_fail = 0
    t2_fail = 0
    half_fail = 0
    all_fail = 0
    for name, g, w in test_cases:
        da = solve_dual_detailed(g, w, "all")
        d1 = solve_dual_detailed(g, w, "type1")
        d2 = solve_dual_detailed(g, w, "type2")
        dh = solve_dual_detailed(g, w, "alpha_half")
        va = da["val"] if da else float("nan")
        v1 = d1["val"] if d1 else float("nan")
        v2 = d2["val"] if d2 else float("nan")
        vh = dh["val"] if dh else float("nan")
        if va > 1e-6:
            all_fail += 1
        if v1 > 1e-6:
            t1_fail += 1
        if v2 > 1e-6:
            t2_fail += 1
        if vh > 1e-6:
            half_fail += 1
        print(f"  {name:22s}: all={va:+.5f} | t1={v1:+.5f} | t2={v2:+.5f} | half={vh:+.5f} | f1={da['f1_total']:.3f} f2={da['f2_total']:.3f}", flush=True)
    print(f"\nSummary fails (>0): all={all_fail}, type1={t1_fail}, type2={t2_fail}, half={half_fail} out of {len(test_cases)} ({time.time()-t0:.2f}s)", flush=True)


if __name__ == "__main__":
    main()
