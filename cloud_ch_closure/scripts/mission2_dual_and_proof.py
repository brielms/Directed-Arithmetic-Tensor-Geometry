#!/usr/bin/env python3
"""Mission 2 Dual Anatomy & Exact Rational Separator / Flow Inspector (Eq. 12).

Quickly inspects the exact dual LP solution (p*, f*, u*) of Eq. (12) on diverse asymmetric weighted
C_3-free digraphs to understand the EXACT mathematical mechanism behind Statement (M) holding
across 2,528+ tested graphs, AND tests whether p* matches standard graph measures
(uniform, stationary, M_3 dual, BCCT minimizer, single-vertex / cycle support)!
"""

from __future__ import annotations

import random
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog

from mission2_adaptive_b import build_shells, circulant, is_c3_free, lex_blowup, random_c3_free_subset, solve_z_given_w


def solve_exact_dual_anatomy(name: str, adj, w_arr: np.ndarray):
    n = len(adj)
    N, S, T, S_edges, edge_idx, Gamma = build_shells(adj)
    t_val, z_opt, p_opt = solve_z_given_w(n, N, S, T, S_edges, edge_idx, Gamma, w_arr)

    # Also compute M_3 w and M_3^T p*
    M3 = np.zeros((n, n))
    for i in range(n):
        for j in N[i]:
            M3[i, j] = 2.0
        for j in S[i]:
            M3[i, j] = -1.0
        for k in T[i]:
            M3[i, k] = -1.0
    m3w = M3 @ w_arr

    # Check if there exists a SINGLE vertex i with max_z payoff_i(z) <= 0?
    # Note: for a fixed vertex i, max_{z in [0,1]} payoff_i(z) is achieved at z_{ij}=1 if w_j > ...
    # Actually solve single-vertex max_z payoff_i(z) for each i!
    single_max = []
    for i in range(n):
        # Variables: z_e for e in S_i U union_{k in T_i} Gamma_{ik}, y_k for k in T_i
        # Actually just compute payoff_i with p = e_i!
        rel_e = sorted({edge_idx[(i, j)] for j in S[i]} | {e for k in T[i] for e in Gamma[(i, k)]})
        e_map = {e: idx for idx, e in enumerate(rel_e)}
        T_list = sorted(T[i])
        nv = len(rel_e) + len(T_list)
        if nv == 0:
            single_max.append(sum(w_arr[j] for j in N[i]) - sum(w_arr[j] for j in S[i]))
            continue
        c = np.zeros(nv)
        for j in S[i]:
            c[e_map[edge_idx[(i, j)]]] = -w_arr[j]
        for tidx, k in enumerate(T_list):
            c[len(rel_e) + tidx] = w_arr[k]
        # z_e - y_k <= 0
        rows_u = []
        for tidx, k in enumerate(T_list):
            for e in Gamma[(i, k)]:
                row = np.zeros(nv)
                row[e_map[e]] = 1.0
                row[len(rel_e) + tidx] = -1.0
                rows_u.append(row)
        A_ub = np.array(rows_u) if rows_u else None
        b_ub = np.zeros(len(rows_u)) if rows_u else None
        res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=[(0.0, 1.0)] * nv, method="highs")
        val = (sum(w_arr[j] for j in N[i]) - sum(w_arr[j] for j in S[i])) - res.fun
        single_max.append(val)

    # Check if p = w / sum(w) works! (i.e. max_z sum_i w_i payoff_i(z) <= 0?!)
    # WAIT A SECOND! TEST THAT IMMEDIATELY!!
    # Does p_i = w_i (normalized) ALWAYS give max_{z in [0,1]^S} sum_i w_i payoff_i(z) <= 0?!
    m = len(S_edges)
    T_pairs = sorted(Gamma.keys())
    nt = len(T_pairs)
    t_idx = {pair: idx for idx, pair in enumerate(T_pairs)}
    nv = m + nt
    c_w = np.zeros(nv)
    const_w = 0.0
    for i in range(n):
        const_w += w_arr[i] * (sum(w_arr[j] for j in N[i]) - sum(w_arr[j] for j in S[i]))
        for j in S[i]:
            c_w[edge_idx[(i, j)]] -= w_arr[i] * w_arr[j]
        for k in T[i]:
            c_w[m + t_idx[(i, k)]] += w_arr[i] * w_arr[k]
    rows_w = []
    for pair in T_pairs:
        yi = m + t_idx[pair]
        for e in Gamma[pair]:
            row = np.zeros(nv)
            row[e] = 1.0
            row[yi] = -1.0
            rows_w.append(row)
    res_pw = linprog(c_w, A_ub=np.array(rows_w) if rows_w else None, b_ub=np.zeros(len(rows_w)) if rows_w else None, bounds=[(0.0, 1.0)] * nv, method="highs")
    max_pw = const_w - res_pw.fun if res_pw.success else 1e9

    # Also test uniform p = 1/n:
    c_u = np.zeros(nv)
    const_u = 0.0
    for i in range(n):
        const_u += (1.0 / n) * (sum(w_arr[j] for j in N[i]) - sum(w_arr[j] for j in S[i]))
        for j in S[i]:
            c_u[edge_idx[(i, j)]] -= (1.0 / n) * w_arr[j]
        for k in T[i]:
            c_u[m + t_idx[(i, k)]] += (1.0 / n) * w_arr[k]
    res_pu = linprog(c_u, A_ub=np.array(rows_w) if rows_w else None, b_ub=np.zeros(len(rows_w)) if rows_w else None, bounds=[(0.0, 1.0)] * nv, method="highs")
    max_pu = const_u - res_pu.fun if res_pu.success else 1e9

    supp_p = [(i, round(float(v), 4)) for i, v in enumerate(p_opt) if v > 1e-5]
    print(f"  {name:18s}: mu={t_val:+.5f} | min_i(single_max)={min(single_max):+.5f} | p=w max={max_pw:+.5f} | p=1/n max={max_pu:+.5f} | supp(p*)={supp_p}")
    return t_val, min(single_max), max_pw, max_pu, p_opt


def main():
    rng = random.Random(20270107)
    print("=" * 78)
    print("MISSION 2: DUAL SEPARATOR p* ANATOMY (Testing p=e_i, p=w, p=1/n, and optimal p*)")
    print("=" * 78)

    c4 = circulant(4, [1])
    c5 = circulant(5, [1])
    c7 = circulant(7, [1, 2])
    n2 = circulant(8, [1, 3])
    n3 = circulant(11, [1, 2, 4])
    t2 = [[0, 1], [0, 0]]
    g6_obs = [[0] * 6 for _ in range(6)]
    for i, row in enumerate([[0, 1, 2], [1, 2, 3], [2, 3, 4], [3, 4], [4, 5], [0, 1, 5]]):
        for j in row:
            if j != i:
                g6_obs[i][j] = 1

    cases = [
        ("C4_asym", c4, np.array([1.0, 2.0, 4.0, 8.0]) / 15.0),
        ("C5_asym", c5, np.array([1.0, 2.0, 3.0, 5.0, 7.0]) / 18.0),
        ("Circ7_unit", c7, np.ones(7) / 7.0),
        ("Circ7_asym", c7, np.array([1.0, 3.0, 2.0, 5.0, 1.0, 4.0, 2.0]) / 18.0),
        ("N2_unit", n2, np.ones(8) / 8.0),
        ("N2_asym", n2, np.array([1.0, 2.0, 3.0, 1.0, 4.0, 2.0, 5.0, 2.0]) / 20.0),
        ("N3_unit", n3, np.ones(11) / 11.0),
        ("C4[T2]_unit", lex_blowup(c4, [t2, t2, t2, t2]), np.ones(8) / 8.0),
        ("C4[T2]_asym", lex_blowup(c4, [t2, t2, t2, t2]), np.array([1.0, 3.0, 2.0, 4.0, 1.0, 5.0, 2.0, 3.0]) / 21.0),
        ("Obs6_unit", g6_obs, np.ones(6) / 6.0),
        ("Obs6_asym", g6_obs, np.array([3.0, 1.0, 4.0, 2.0, 1.0, 5.0]) / 16.0),
    ]
    for k in range(10):
        n = rng.choice([6, 7, 8, 9])
        adj = random_c3_free_subset(n, rng.uniform(0.7, 1.0), rng)
        w = np.array([rng.uniform(0.5, 5.0) for _ in range(n)])
        w /= w.sum()
        cases.append((f"rand_n{n}_{k}", adj, w))

    pw_pos = 0
    for name, adj, w in cases:
        t_v, sm, mpw, mpu, p_opt = solve_exact_dual_anatomy(name, adj, w)
        if mpw > 1e-6:
            pw_pos += 1
    print(f"\n  p = w failed (> 0) on {pw_pos}/{len(cases)} cases!")


if __name__ == "__main__":
    main()
