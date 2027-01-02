#!/usr/bin/env python3
"""Helper to extract clean exact rational certificates for w3_m2_verify_exact.py."""

from __future__ import annotations

import json
import os
import random
import sys
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from w3_m2_euler_crucible import (
    build_g6_bip,
    build_g8_marc,
    build_g9_canon,
    build_handle_circle,
    build_obs6,
    build_random_sc_girth,
    build_shells,
    circulant,
    directed_girth,
    is_c3_free,
    is_strongly_connected,
    solve_euler_support_given_w,
    test_euler_bound_fixed_w,
    test_euler_bound_opt_w,
)


def to_clean_frac(x: float, max_den: int = 120) -> Fraction:
    return Fraction(x).limit_denominator(max_den)


def extract_euler_support_dual_flow(adj: list[list[int]], w_int: list[int]):
    """Solve primal LP for (M_Euler_support) to extract exact rational circulation f AND dual flows x_{(i,k)->e}!"""
    n = len(adj)
    N, S, T, S_edges, e_idx, Gamma, T_pairs, arcs = build_shells(adj)
    ms = len(S_edges)
    nt = len(T_pairs)
    ma = len(arcs)
    # Enumerate flow variables: (tidx, e_pos) for each pair and e in Gamma[pair]
    flow_vars = []
    for tidx, pair in enumerate(T_pairs):
        for e in Gamma[pair]:
            flow_vars.append((tidx, e))
    nf = len(flow_vars)
    # Variables: [f_0..f_{ma-1}, r_0..r_{ms-1}, x_0..x_{nf-1}]
    nv = ma + ms + nf
    c = np.zeros(nv)
    # Objective: sum_i lambda_i (w(N_i) - w(S_i)) + sum_{sidx} r_{sidx}
    # where lambda_u = sum_{(u,v)} f_{u,v}
    for aidx, (u, v) in enumerate(arcs):
        c[aidx] = float(sum(w_int[j] for j in N[u]) - sum(w_int[j] for j in S[u]))
    for sidx in range(ms):
        c[ma + sidx] = 1.0

    # Equality constraints:
    # (1) Flow conservation for u = 0..n-1: sum_v f(u,v) - sum_v f(v,u) = 0
    # (2) Normalization: sum f = 1
    A_eq = np.zeros((n + 1, nv))
    b_eq = np.zeros(n + 1)
    for aidx, (u, v) in enumerate(arcs):
        A_eq[u, aidx] += 1.0
        A_eq[v, aidx] -= 1.0
        A_eq[n, aidx] = 1.0
    b_eq[n] = 1.0

    # Inequality constraints:
    # (1) Supply cap at each (i, k) in T_pairs: sum_e x_{(i,k)->e} - w_k * sum_{(i,v)} f_{i,v} <= 0
    # (2) Residual at each (i, j) in S_edges: w_j * sum_{(i,v)} f_{i,v} - sum_{(a,k)->(i,j)} x - r_{i,j} <= 0
    rows, cols, vals = [], [], []
    out_arcs = [[] for _ in range(n)]
    for aidx, (u, v) in enumerate(arcs):
        out_arcs[u].append(aidx)

    # Map flow_vars by tidx and by edge e
    fv_by_t = [[] for _ in range(nt)]
    fv_by_e = [[] for _ in range(ms)]
    for fidx, (tidx, e) in enumerate(flow_vars):
        fv_by_t[tidx].append(fidx)
        fv_by_e[e].append(fidx)

    for tidx, (i, k) in enumerate(T_pairs):
        for fidx in fv_by_t[tidx]:
            rows.append(tidx)
            cols.append(ma + ms + fidx)
            vals.append(1.0)
        for aidx in out_arcs[i]:
            rows.append(tidx)
            cols.append(aidx)
            vals.append(-float(w_int[k]))

    for sidx, (i, j) in enumerate(S_edges):
        r = nt + sidx
        for aidx in out_arcs[i]:
            rows.append(r)
            cols.append(aidx)
            vals.append(float(w_int[j]))
        for fidx in fv_by_e[sidx]:
            rows.append(r)
            cols.append(ma + ms + fidx)
            vals.append(-1.0)
        rows.append(r)
        cols.append(ma + sidx)
        vals.append(-1.0)

    A_ub = csc_matrix((vals, (rows, cols)), shape=(nt + ms, nv))
    res = linprog(c, A_ub=A_ub, b_ub=np.zeros(nt + ms), A_eq=A_eq, b_eq=b_eq, bounds=[(0.0, None)] * nv, method="highs")
    assert res.success
    f_dict = {arcs[a]: to_clean_frac(float(res.x[a]), 240) for a in range(ma) if res.x[a] > 1e-8}
    x_dict = {
        (T_pairs[flow_vars[k][0]], S_edges[flow_vars[k][1]]): to_clean_frac(float(res.x[ma + ms + k]), 240)
        for k in range(nf)
        if res.x[ma + ms + k] > 1e-8
    }
    return float(res.fun), f_dict, x_dict


def main():
    # 1. G7_unw_eb exact potential & Euler-support dual flow!
    g7 = [
        [0, 1, 0, 0, 1, 1, 1],
        [0, 0, 1, 0, 0, 0, 1],
        [0, 0, 0, 1, 0, 0, 0],
        [1, 0, 0, 0, 0, 0, 0],
        [0, 0, 1, 0, 0, 1, 0],
        [0, 1, 1, 0, 0, 0, 0],
        [0, 0, 0, 0, 1, 0, 0],
    ]
    w7 = np.ones(7)
    mu7, phi7, _ = test_euler_bound_fixed_w(g7, w7)
    phi7_f = [to_clean_frac(x, 60) for x in phi7]
    print("=== G7_unw_eb (n=7, unweighted) ===")
    print("mu7 (unnorm) =", mu7, "phi7 =", [(p.numerator, p.denominator) for p in phi7_f])
    N7, S7, T7, _, _, _, _, arcs7 = build_shells(g7)
    margins7 = [Fraction(len(N7[u]) - len(S7[v] & T7[u])) + phi7_f[v] - phi7_f[u] for u, v in arcs7]
    print("exact min arc margin =", min(margins7), "all > 0?", all(m > 0 for m in margins7))
    val7, f7, x7 = extract_euler_support_dual_flow(g7, [1] * 7)
    print("Euler_support val (unnorm) =", val7)
    print("f7 =", {k: (v.numerator, v.denominator) for k, v in f7.items()})
    print("sum f7 =", sum(f7.values(), Fraction(0)))
    print("x7 count =", len(x7))
    print("x7 =", {k: (v.numerator, v.denominator) for k, v in x7.items()})

    # 2. G_9 exact potentials & binary z!
    g9 = build_g9_canon()
    w9_int = [1, 4, 1, 1, 4, 1, 1, 1, 2]
    w9 = np.array(w9_int, dtype=float)
    mu9, phi9_eb, _ = test_euler_bound_fixed_w(g9, w9)
    ves9, zes9, phi9_es, _, _ = solve_euler_support_given_w(g9, w9)
    print("\n=== G_9 (n=9, non-bipartite, w=[1,4,1,1,4,1,1,1,2], sum=16) ===")
    phi9_eb_f = [to_clean_frac(x, 60) for x in phi9_eb]
    phi9_es_f = [to_clean_frac(x, 60) for x in phi9_es]
    N9, S9, T9, S9_edges, _, Gamma9, _, arcs9 = build_shells(g9)
    print("mu9 (unnorm) =", mu9, "phi9_eb =", [(p.numerator, p.denominator) for p in phi9_eb_f])
    m9_eb = [
        Fraction(sum(w9_int[j] for j in N9[u]) - sum(w9_int[j] for j in (S9[v] & T9[u]))) + phi9_eb_f[v] - phi9_eb_f[u]
        for u, v in arcs9
    ]
    print("G_9 EB min arc margin =", min(m9_eb))
    z9_bin = {S9_edges[i]: int(round(zes9[i])) for i in range(len(S9_edges)) if zes9[i] > 0.5}
    print("G_9 ES val (unnorm) =", ves9, "z9_ones =", sorted(z9_bin.keys()))
    print("phi9_es =", [(p.numerator, p.denominator) for p in phi9_es_f])
    # Exact check of payoff_u(z9_bin) + phi9_es[v] - phi9_es[u]
    pay9 = []
    for i in range(9):
        val = Fraction(sum(w9_int[j] for j in N9[i]) - sum(w9_int[j] for j in S9[i]))
        for j in S9[i]:
            val += Fraction(w9_int[j] * z9_bin.get((i, j), 0))
        for k in T9[i]:
            mx = max((z9_bin.get(S9_edges[e], 0) for e in Gamma9[(i, k)]), default=0)
            val -= Fraction(w9_int[k] * mx)
        pay9.append(val)
    print("G_9 payoffs at z9_bin =", [int(x) for x in pay9])
    m9_es = [pay9[u] + phi9_es_f[v] - phi9_es_f[u] for u, v in arcs9]
    print("G_9 ES min arc margin =", min(m9_es))

    # 3. G8_marc exact universal 4-cycle coefficients!
    g8 = build_g8_marc()
    N8, S8, T8, _, _, _, _, _ = build_shells(g8)
    c4_8 = [(0, 2), (2, 1), (1, 6), (6, 0)]
    coeffs8 = [0] * 8
    for u, v in c4_8:
        assert g8[u][v] == 1
        for x in N8[u]:
            coeffs8[x] += 1
        for x in (S8[v] & T8[u]):
            coeffs8[x] -= 1
    print("\n=== G8_marc universal 4-cycle 0->2->1->6->0 ===")
    print("vertex coeffs =", coeffs8)

    # 4. Find clean girth-5 (M_Euler_bound) breaker & extract exact potential + Euler_support dual!
    rng = random.Random(2027010203)
    g5_w = None
    for nr in [10, 11, 12]:
        for k in range(100):
            g = build_random_sc_girth(nr, 5, rng)
            if g is None:
                continue
            t_o, w_o, _ = test_euler_bound_opt_w(g, min_w=0.0)
            if t_o > 1e-6:
                t_p, w_p, _ = test_euler_bound_opt_w(g, min_w=0.01)
                if t_p > 1e-6:
                    # Try small integer weights
                    for scale in [10, 15, 20, 30, 50]:
                        wi = [max(1, int(round(x * scale))) for x in w_p]
                        mu_g, phi_g, _ = test_euler_bound_fixed_w(g, np.array(wi, dtype=float))
                        if mu_g > 1e-6:
                            ves_g, _, _, _, _ = solve_euler_support_given_w(g, np.array(wi, dtype=float))
                            g5_w = (g, wi, mu_g, phi_g, ves_g)
                            break
            if g5_w is not None:
                break
        if g5_w is not None:
            break
    if g5_w is not None:
        g, wi, mu_g, phi_g, ves_g = g5_w
        phi_gf = [to_clean_frac(x, 60) for x in phi_g]
        Ng, Sg, Tg, _, _, _, _, arcsg = build_shells(g)
        mg = [Fraction(sum(wi[j] for j in Ng[u]) - sum(wi[j] for j in (Sg[v] & Tg[u]))) + phi_gf[v] - phi_gf[u] for u, v in arcsg]
        val_es_g, fg, xg = extract_euler_support_dual_flow(g, wi)
        print(f"\n=== Girth-5 EB Breaker (n={len(g)}, g={directed_girth(g)}, m={len(arcsg)}) ===")
        print("adj =", g)
        print("w =", wi, "sum =", sum(wi))
        print("phi =", [(p.numerator, p.denominator) for p in phi_gf])
        print("min arc margin =", min(mg), "all > 0?", all(m > 0 for m in mg))
        print("Euler_support val (unnorm) =", val_es_g, "len(f) =", len(fg), "len(x) =", len(xg))
        print("f_g5 =", {k: (v.numerator, v.denominator) for k, v in fg.items()})
        print("x_g5 =", {k: (v.numerator, v.denominator) for k, v in xg.items()})


if __name__ == "__main__":
    main()
