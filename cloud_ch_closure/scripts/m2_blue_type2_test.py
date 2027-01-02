#!/usr/bin/env python3
"""M2-BLUE: EXACT LP test of the Type-2-Only Universal Measure Conjecture!

By exact algebraic identity:
    max_{z in [0,1]^S} sum_i p_i payoff^{(2)}_i(z; w) = sum_k w_k * single_max_{A^op}(k; p),
where single_max_{A^op}(k; p) = p(N^-(k)) - MaxFlow_p(T^-(k) -> S^-(k)).
By Sion's minimax theorem:
    theta^{(2)}(A) := max_{w in Delta} mu^{(2)}(A, w)
                    = min_{p in Delta} max_{k in V} single_max_{A^op}(k; p)!

Moreover, theta^{(2)}(A) <= 0  IMPLIES  Statement (M) FOR ALL w > 0 WITH A SINGLE w-INDEPENDENT p*!
Let's solve theta^{(2)}(A) EXACTLY via a single LP across ALL n=5, named graphs, blowups, and 1,000+ random C_3-free graphs!
"""

from __future__ import annotations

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


def solve_theta2(adj: list[list[int]]):
    """Solve EXACTLY:
      min_{theta, p in Delta(V), g >= 0} theta
      s.t. for each k in V:
         sum_{i in N^-(k)} p_i - sum_{(i,j) in E_k} g_{k,i,j} <= theta
         sum_{j : (i,j) in E_k} g_{k,i,j} <= p_i   for i in T^-(k)
         sum_{i : (i,j) in E_k} g_{k,i,j} <= p_j   for j in S^-(k)
      where E_k = {(i, j) : i in T^-(k), j in S^-(k), i -> j}.
    """
    n = len(adj)
    N, S, T, _, _, _ = build_shells(adj)
    # Reverse shells:
    Nm = [set() for _ in range(n)]
    Sm = [set() for _ in range(n)]
    Tm = [set() for _ in range(n)]
    for i in range(n):
        for k in N[i]:
            Nm[k].add(i)
        for k in S[i]:
            Sm[k].add(i)
        for k in T[i]:
            Tm[k].add(i)

    # Variables: [theta, p_0..p_{n-1}, g_0..g_{ng-1}]
    g_vars = []  # (k, i, j)
    k_to_g = [[] for _ in range(n)]
    ki_to_g = {}
    kj_to_g = {}
    for k in range(n):
        for i in sorted(Tm[k]):
            for j in sorted(Sm[k]):
                if j in N[i]:
                    gidx = len(g_vars)
                    g_vars.append((k, i, j))
                    k_to_g[k].append(gidx)
                    ki_to_g.setdefault((k, i), []).append(gidx)
                    kj_to_g.setdefault((k, j), []).append(gidx)

    ng = len(g_vars)
    nv = 1 + n + ng
    c = np.zeros(nv)
    c[0] = 1.0  # minimize theta

    ub_rows = []
    # 1) For each k: sum_{i in Nm[k]} p_i - sum_{g in k_to_g[k]} g - theta <= 0
    for k in range(n):
        r = np.zeros(nv)
        r[0] = -1.0
        for i in Nm[k]:
            r[1 + i] = 1.0
        for gidx in k_to_g[k]:
            r[1 + n + gidx] = -1.0
        ub_rows.append(r)

    # 2) Capacity on T^-(k): sum_j g_{k,i,j} - p_i <= 0
    for (k, i), gidxs in ki_to_g.items():
        r = np.zeros(nv)
        r[1 + i] = -1.0
        for gidx in gidxs:
            r[1 + n + gidx] = 1.0
        ub_rows.append(r)

    # 3) Capacity on S^-(k): sum_i g_{k,i,j} - p_j <= 0
    for (k, j), gidxs in kj_to_g.items():
        r = np.zeros(nv)
        r[1 + j] = -1.0
        for gidx in gidxs:
            r[1 + n + gidx] = 1.0
        ub_rows.append(r)

    A_ub = np.array(ub_rows)
    b_ub = np.zeros(len(ub_rows))
    A_eq = np.zeros((1, nv))
    A_eq[0, 1 : 1 + n] = 1.0
    b_eq = np.array([1.0])
    bounds = [(None, None)] + [(0.0, None)] * (n + ng)
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
    if not res.success:
        return None, None, None
    theta = float(res.x[0])
    p = res.x[1 : 1 + n]
    # Dual weights w on the first n inequalities!
    w_dual = -res.ineqlin.marginals[:n] if res.ineqlin is not None else None
    return theta, p, w_dual


def solve_theta_NS_and_NT(adj: list[list[int]]):
    """Also check weaker condition: exists p in Delta s.t. forall k, p(N^-(k)) <= min(p(S^-(k)), p(T^-(k)))!"""
    n = len(adj)
    N, S, T, _, _, _ = build_shells(adj)
    Nm = [set() for _ in range(n)]
    Sm = [set() for _ in range(n)]
    Tm = [set() for _ in range(n)]
    for i in range(n):
        for k in N[i]:
            Nm[k].add(i)
        for k in S[i]:
            Sm[k].add(i)
        for k in T[i]:
            Tm[k].add(i)
    nv = 1 + n
    c = np.zeros(nv)
    c[0] = 1.0
    ub_rows = []
    for k in range(n):
        r1 = np.zeros(nv)
        r1[0] = -1.0
        for i in Nm[k]:
            r1[1 + i] += 1.0
        for i in Sm[k]:
            r1[1 + i] -= 1.0
        ub_rows.append(r1)
        r2 = np.zeros(nv)
        r2[0] = -1.0
        for i in Nm[k]:
            r2[1 + i] += 1.0
        for i in Tm[k]:
            r2[1 + i] -= 1.0
        ub_rows.append(r2)
    A_ub = np.array(ub_rows)
    b_ub = np.zeros(len(ub_rows))
    A_eq = np.zeros((1, nv))
    A_eq[0, 1:] = 1.0
    b_eq = np.array([1.0])
    bounds = [(None, None)] + [(0.0, None)] * n
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
    return float(res.x[0]), res.x[1:]


def main():
    t0 = time.time()
    rng = random.Random(20270109)
    print("=" * 82, flush=True)
    print("EXACT TEST OF TYPE-2-ONLY UNIVERSAL MEASURE: theta^(2)(A) <= 0 ?", flush=True)
    print("=" * 82, flush=True)

    # 1. ALL n=5 C_3-free graphs (774 total, 324 SC)
    g5_all = enumerate_c3_free_n(5)
    max_th_5 = -1e9
    pos_5 = 0
    for g in g5_all:
        th, p, wd = solve_theta2(g)
        if th > max_th_5:
            max_th_5 = th
        if th > 1e-7:
            pos_5 += 1
    print(f"[n=5 ALL 774 C_3-free]: max theta^(2) = {max_th_5:+.8f}, failures (>1e-7) = {pos_5}", flush=True)

    # 2. Named graphs + blowups + circulants!
    c4 = circulant(4, [1])
    c5 = circulant(5, [1])
    c7 = circulant(7, [1, 2])
    n2 = circulant(8, [1, 3])
    n3 = circulant(11, [1, 2, 4])
    t2 = [[0, 1], [0, 0]]
    t3 = [[0, 1, 1], [0, 0, 1], [0, 0, 0]]
    p3 = [[0, 1, 0], [0, 0, 1], [0, 0, 0]]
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
        ("C4[P3,T2,1,1]", lex_blowup(c4, [p3, t2, [[0]], [[0]]])),
        ("C5[T2,T2,1,1,1]", lex_blowup(c5, [t2, t2, [[0]], [[0]], [[0]]])),
        ("Circ7[T2,T2,1..]", lex_blowup(c7, [t2, t2] + [[[0]]] * 5)),
        ("N2[T2,1..]", lex_blowup(n2, [t2] + [[[0]]] * 7)),
        ("Obs6_sec7", g6_obs),
    ]
    for name, g in named:
        th, p, wd = solve_theta2(g)
        th_nsnt, _ = solve_theta_NS_and_NT(g)
        supp = [(i, round(float(v), 4)) for i, v in enumerate(p) if v > 1e-5]
        print(f"  {name:20s}: theta^(2)={th:+.7f} | theta_NS_NT={th_nsnt:+.7f} | supp(p*)={supp}", flush=True)

    # 3. 1,500 random C_3-free graphs across n=6..15 (dense, sparse, mutations of circulants/blowups)!
    print("\nSweeping 1,500 random + mutated C_3-free graphs (n=6..15)...", flush=True)
    fails = []
    max_th = -1e9
    for k in range(1500):
        if k < 1000:
            n = rng.choice([6, 7, 8, 9, 10, 11, 12, 13, 14])
            g = random_c3_free_subset(n, rng.uniform(0.5, 1.0), rng)
        elif k < 1300:
            # Mutated blowups & circulants
            base = rng.choice([
                lex_blowup(c7, [t2, [[0]], t2, [[0]], [[0]], [[0]], [[0]]]),
                lex_blowup(c4, [t3, t2, t2, t2]),
                lex_blowup(c5, [t3, t2, t2, [[0]], [[0]]]),
                n3,
                circulant(13, [1, 3, 4]),
                circulant(14, [1, 3, 5]),
            ])
            nn = len(base)
            g = [row[:] for row in base]
            for _ in range(rng.randint(1, 15)):
                u, v = rng.randrange(nn), rng.randrange(nn)
                if u == v:
                    continue
                if g[u][v]:
                    g[u][v] = 0
                elif not g[v][u] and not any(g[v][w] and g[w][u] for w in range(nn)):
                    g[u][v] = 1
        else:
            # Reversed random dense C_3-free graphs & graphs with high out-degree
            n = rng.choice([7, 8, 9, 10, 11, 12])
            g = random_c3_free_subset(n, 1.0, rng)
            # Also try reversing it
            if k % 2 == 0:
                g = [[g[j][i] for j in range(n)] for i in range(n)]
        assert is_c3_free(g)
        th, p, wd = solve_theta2(g)
        if th > max_th:
            max_th = th
        if th > 1e-7:
            th_nsnt, _ = solve_theta_NS_and_NT(g)
            fails.append((len(g), k, th, th_nsnt, g, p, wd))
            if len(fails) <= 10:
                print(f"  [FAIL #{len(fails)}] n={len(g)} k={k}: theta^(2)={th:+.7f} | theta_NS_NT={th_nsnt:+.7f} | SC={is_strongly_connected(g)}", flush=True)
                print(f"     w_adv = {np.round(wd, 4)}", flush=True)
                print(f"     adj = {g}", flush=True)
    print(f"\nTOTAL: max theta^(2) = {max_th:+.8f}, failures = {len(fails)} / 1500 ({time.time()-t0:.2f}s)", flush=True)


if __name__ == "__main__":
    main()
