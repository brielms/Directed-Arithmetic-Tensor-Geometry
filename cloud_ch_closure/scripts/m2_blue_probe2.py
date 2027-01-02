#!/usr/bin/env python3
"""M2-BLUE Probe 2:
1. Analyze the Type-2-only counterexamples (G9, G11, G12) under full Statement (M),
   fixed alpha-splits (alpha * Type-1 + (1-alpha) * Type-2), and binary vs fractional z!
2. Test w-dependent candidate measures p(A, w):
   - w-weighted Markov stationary distribution on A (P_{ij} = A_{ij} w_j / w(N_i))
   - w-weighted Markov stationary distribution on A^op (P_{ij} = A_{ji} w_j / w(N^-(i)))
   - w-weighted Perron left/right eigenvectors of A and A*diag(w)
   - Weighted SNC / BCCT q=2 minimal-extension duals
   - Dual of M_3 (w-independent p* with p*^T M_3 <= 0)
3. Exact rational (Fraction) dual (p*, f*, u*) extraction & support anatomy on 25+ diverse graphs!
"""

from __future__ import annotations

import math
import random
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog

from mission2_adaptive_b import (
    build_shells,
    circulant,
    is_c3_free,
    is_strongly_connected,
    lex_blowup,
    random_c3_free_subset,
    solve_z_given_w,
)
from m2_blue_probe1 import solve_dual_detailed
from m2_blue_type2_test import solve_theta2


def eval_fixed_p_max_z(adj, w: np.ndarray, p: np.ndarray) -> float:
    """Compute exact max_{z in [0,1]^S} sum_i p_i payoff_i(z; w) for fixed p and w."""
    n = len(adj)
    N, S, T, S_edges, edge_idx, Gamma = build_shells(adj)
    m = len(S_edges)
    T_pairs = sorted(Gamma.keys())
    nt = len(T_pairs)
    t_idx = {pair: idx for idx, pair in enumerate(T_pairs)}
    const_val = sum(p[i] * (sum(w[j] for j in N[i]) - sum(w[j] for j in S[i])) for i in range(n))
    nv = m + nt
    if nv == 0:
        return float(const_val)
    c = np.zeros(nv)
    for i in range(n):
        for j in S[i]:
            c[edge_idx[(i, j)]] -= p[i] * w[j]
        for k in T[i]:
            c[m + t_idx[(i, k)]] += p[i] * w[k]
    rows = []
    for pair in T_pairs:
        yi = m + t_idx[pair]
        for e in Gamma[pair]:
            r = np.zeros(nv)
            r[e] = 1.0
            r[yi] = -1.0
            rows.append(r)
    A_ub = np.array(rows) if rows else None
    b_ub = np.zeros(len(rows)) if rows else None
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=[(0.0, 1.0)] * nv, method="highs")
    return float(const_val - res.fun)


def solve_alpha_split(adj, w: np.ndarray, alpha: float):
    """Dual LP forcing exactly alpha fraction of each p_i w_k onto Type-1 and (1-alpha) onto Type-2."""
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
        a1 = [a for a in pair_to_arcs[pidx] if arcs[a][2] == 1]
        a2 = [a for a in pair_to_arcs[pidx] if arcs[a][2] == 2]
        assert a1 and a2
        r1 = np.zeros(nv)
        r1[i] = -alpha * w[k]
        for a in a1:
            r1[n + m + a] = 1.0
        eq_rows.append(r1)
        eq_rhs.append(0.0)
        r2 = np.zeros(nv)
        r2[i] = -(1.0 - alpha) * w[k]
        for a in a2:
            r2[n + m + a] = 1.0
        eq_rows.append(r2)
        eq_rhs.append(0.0)

    ub_rows = []
    for e, (a, b) in enumerate(S_edges):
        r = np.zeros(nv)
        r[a] = w[b]
        r[n + e] = -1.0
        for aidx in edge_to_arcs[e]:
            r[n + m + aidx] = -1.0
        ub_rows.append(r)

    res = linprog(c, A_ub=np.array(ub_rows) if ub_rows else None,
                  b_ub=np.zeros(len(ub_rows)) if ub_rows else None,
                  A_eq=np.array(eq_rows), b_eq=np.array(eq_rhs),
                  bounds=[(0.0, None)] * nv, method="highs")
    return float(res.fun) if res.success else float("nan"), (res.x[:n] if res.success else None)


def solve_primal_type2(adj, w: np.ndarray):
    """Solve primal LP for Type-2-only: max_{z in [0,1]^S} min_i payoff^{(2)}_i(z; w)."""
    n = len(adj)
    N, S, T, S_edges, edge_idx, Gamma = build_shells(adj)
    m = len(S_edges)
    T_pairs = sorted(Gamma.keys())
    nt = len(T_pairs)
    t_idx = {pair: idx for idx, pair in enumerate(T_pairs)}
    nv = 1 + m + nt
    c = np.zeros(nv)
    c[0] = -1.0
    rows = []
    rhs = []
    for i in range(n):
        r = np.zeros(nv)
        r[0] = 1.0
        for j in S[i]:
            r[1 + edge_idx[(i, j)]] = -w[j]
        for k in T[i]:
            r[1 + m + t_idx[(i, k)]] = w[k]
        rows.append(r)
        rhs.append(sum(w[j] for j in N[i]) - sum(w[j] for j in S[i]))
    for (i, k) in T_pairs:
        yi = 1 + m + t_idx[(i, k)]
        for e in Gamma[(i, k)]:
            a, b = S_edges[e]
            if a != i:  # Type-2 only!
                r = np.zeros(nv)
                r[1 + e] = 1.0
                r[yi] = -1.0
                rows.append(r)
                rhs.append(0.0)
    res = linprog(c, A_ub=np.array(rows), b_ub=np.array(rhs),
                  bounds=[(None, None)] + [(0.0, 1.0)] * (m + nt), method="highs")
    return float(res.x[0]), res.x[1 : 1 + m]


def markov_stationary(adj, w: np.ndarray, reverse: bool = False) -> np.ndarray:
    """Stationary distribution of w-weighted random walk on adj (or adj^T)."""
    n = len(adj)
    A = np.array(adj, dtype=float)
    if reverse:
        A = A.T
    P = np.zeros((n, n))
    for i in range(n):
        row = A[i] * w
        s = row.sum()
        if s > 0:
            P[i] = row / s
        else:
            P[i, i] = 1.0
    # Power iteration / linear solve for left eigenvector p^T P = p^T
    # Use small teleportation 1e-12 to handle reducibility cleanly
    P_reg = (1.0 - 1e-10) * P + 1e-10 / n
    vals, vecs = np.linalg.eig(P_reg.T)
    idx = np.argmin(np.abs(vals - 1.0))
    v = np.real(vecs[:, idx])
    if v.sum() < 0:
        v = -v
    v = np.maximum(v, 0.0)
    return v / v.sum()


def solve_m3_dual(adj) -> np.ndarray:
    """Find w-independent p in Delta minimizing max_j (p^T M_3)_j."""
    n = len(adj)
    N, S, T, _, _, _ = build_shells(adj)
    M3 = np.zeros((n, n))
    for i in range(n):
        for j in N[i]:
            M3[i, j] = 2.0
        for j in S[i]:
            M3[i, j] = -1.0
        for k in T[i]:
            M3[i, k] = -1.0
    # min t s.t. M3^T p <= t * 1, sum p = 1, p >= 0
    nv = 1 + n
    c = np.zeros(nv)
    c[0] = 1.0
    A_ub = np.zeros((n, nv))
    A_ub[:, 0] = -1.0
    A_ub[:, 1:] = M3.T
    A_eq = np.zeros((1, nv))
    A_eq[0, 1:] = 1.0
    res = linprog(c, A_ub=A_ub, b_ub=np.zeros(n), A_eq=A_eq, b_eq=np.array([1.0]),
                  bounds=[(None, None)] + [(0.0, None)] * n, method="highs")
    return res.x[1:]


def solve_snc_dual(adj) -> np.ndarray:
    """Find w-independent p in Delta minimizing max_j (p(N^-(j)) - p(S^-(j)))."""
    n = len(adj)
    N, S, T, _, _, _ = build_shells(adj)
    M2 = np.zeros((n, n))
    for i in range(n):
        for j in N[i]:
            M2[i, j] = 1.0
        for j in S[i]:
            M2[i, j] = -1.0
    nv = 1 + n
    c = np.zeros(nv)
    c[0] = 1.0
    A_ub = np.zeros((n, nv))
    A_ub[:, 0] = -1.0
    A_ub[:, 1:] = M2.T
    A_eq = np.zeros((1, nv))
    A_eq[0, 1:] = 1.0
    res = linprog(c, A_ub=A_ub, b_ub=np.zeros(n), A_eq=A_eq, b_eq=np.array([1.0]),
                  bounds=[(None, None)] + [(0.0, None)] * n, method="highs")
    return res.x[1:]


def main():
    # G9 = FAIL #9 from m2_blue_type2_test.py!
    G9 = [
        [0, 1, 0, 1, 0, 0, 1, 1, 1],
        [0, 0, 0, 0, 0, 1, 0, 0, 0],
        [0, 1, 0, 0, 1, 0, 0, 0, 0],
        [0, 1, 1, 0, 0, 0, 0, 0, 0],
        [1, 0, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 1, 0, 0, 0, 1],
        [0, 1, 1, 1, 0, 1, 0, 1, 1],
        [0, 1, 1, 1, 0, 1, 0, 0, 1],
        [0, 0, 1, 1, 0, 0, 0, 0, 0],
    ]
    assert is_c3_free(G9) and is_strongly_connected(G9)
    # Exact positive perturbation of w_adv for G9:
    # w_adv = [1/14, 4/14, 0, 1/14, 5/14, 1/14, 0, 0, 2/14]
    w9_raw = np.array([1, 4, 0, 1, 5, 1, 0, 0, 2], dtype=float)
    w9_pos = w9_raw + 0.01
    w9_pos /= w9_pos.sum()

    print("=" * 82)
    print("PART 1: DISSECTION OF G9 (Type-2-only & No-Universal-p* Counterexample, n=9 SC)")
    print("=" * 82)
    t2_val, z2_opt = solve_primal_type2(G9, w9_pos)
    print(f"  G9 with w9_pos: mu^(2) (Type-2 only) = {t2_val:+.6f}")
    print(f"  z2_opt unique values: {sorted(set(round(float(x), 4) for x in z2_opt))}")
    # Check if BINARY z works for Type-2-only on G9!
    # Round z2_opt to 0/1 at thresholds
    N, S, T, S_edges, edge_idx, Gamma = build_shells(G9)
    best_bin_t2 = -1e9
    for thr in [0.1, 0.25, 0.5, 0.75, 0.9]:
        zb = (z2_opt >= thr).astype(float)
        payoffs = []
        for i in range(9):
            v = sum(w9_pos[j] for j in N[i]) - sum(w9_pos[j] for j in S[i])
            v += sum(w9_pos[j] * zb[edge_idx[(i, j)]] for j in S[i])
            for k in T[i]:
                mx = max(zb[e] for e in Gamma[(i, k)] if S_edges[e][0] != i)
                v -= w9_pos[k] * mx
            payoffs.append(v)
        best_bin_t2 = max(best_bin_t2, min(payoffs))
    print(f"  Best threshold-binary z for Type-2-only on G9: {best_bin_t2:+.6f}")

    # Sweep alpha in [0, 1] on G9(w9_pos) AND on N3(w_t1_fail)!
    da_g9 = solve_dual_detailed(G9, w9_pos, "all")
    print(f"  G9 full mu(all) = {da_g9['val']:+.6f}, supp(p*) = {[(i, round(float(v), 4)) for i,v in enumerate(da_g9['p']) if v>1e-5]}")
    print("  G9 alpha-split sweep (alpha=Type-1 fraction):")
    for a in [0.0, 0.1, 0.25, 0.5, 0.75, 0.9, 1.0]:
        val, _ = solve_alpha_split(G9, w9_pos, a)
        print(f"    alpha={a:.2f}: val={val:+.6f}")

    # Also test N3 with our Type-1-failing weight!
    n3 = circulant(11, [1, 2, 4])
    w_n3_t1 = np.array([0.0459, 0.0495, 0.0424, 0.001, 0.1908, 0.106, 0.001, 0.4028, 0.001, 0.0777, 0.0848])
    w_n3_t1 /= w_n3_t1.sum()
    print("\n  N3 (Type-1-fail weight) alpha-split sweep:")
    for a in [0.0, 0.1, 0.25, 0.5, 0.75, 0.9, 1.0]:
        val, _ = solve_alpha_split(n3, w_n3_t1, a)
        print(f"    alpha={a:.2f}: val={val:+.6f}")

    # NOW TEST: DOES FIXED alpha=0.5 EVER FAIL?!
    print("\n" + "=" * 82)
    print("PART 2: CAN FIXED alpha=0.5 (50% Type-1 + 50% Type-2) EVER FAIL?!")
    print("=" * 82)
    # Wait: test G9 + N3 + 300 random graphs with adversarial w search for alpha=0.5!
    # Note: for fixed alpha, what is the primal of alpha-split?
    # Primal has TWO epigraphs per (i,k): y^{(1)}_{ik} >= z_e (e in Gamma^1_{ik}) and y^{(2)}_{ik} >= z_e (e in Gamma^2_{ik}),
    # with penalty -w_k (alpha y^{(1)}_{ik} + (1-alpha) y^{(2)}_{ik})!
    # Notice: alpha * max(Type1) + (1-alpha) * max(Type2) <= max(Type1 U Type2)!
    # So primal_alpha >= primal_all! Let's search over w AND z for primal_{0.5} > 0!
    rng = random.Random(20270110)

    def attack_alpha_half(adj, trials=40):
        n = len(adj)
        N, S, T, S_edges, edge_idx, Gamma = build_shells(adj)
        m = len(S_edges)
        best = -1e9
        best_w = None
        for tr in range(trials):
            if tr == 0:
                z = np.full(m, 0.5)
            elif tr == 1:
                z = np.zeros(m)
            elif tr == 2:
                z = np.ones(m)
            elif tr < trials // 2:
                z = np.array([rng.choice([0.0, 1.0]) for _ in range(m)])
            else:
                z = np.array([rng.choice([0.0, 0.5, 1.0]) for _ in range(m)])
            # Build payoff matrix C_{0.5}(z)
            C = np.zeros((n, n))
            for i in range(n):
                for j in N[i]:
                    C[i, j] = 1.0
                for j in S[i]:
                    C[i, j] = z[edge_idx[(i, j)]] - 1.0
                for k in T[i]:
                    m1 = max(z[e] for e in Gamma[(i, k)] if S_edges[e][0] == i)
                    m2 = max(z[e] for e in Gamma[(i, k)] if S_edges[e][0] != i)
                    C[i, k] = -0.5 * m1 - 0.5 * m2
            # Maximize t s.t. C w >= t * 1, sum w = 1, w >= 1e-5
            c = np.zeros(1 + n)
            c[0] = -1.0
            A_ub = np.zeros((n, 1 + n))
            A_ub[:, 0] = 1.0
            A_ub[:, 1:] = -C
            A_eq = np.zeros((1, 1 + n))
            A_eq[0, 1:] = 1.0
            res = linprog(c, A_ub=A_ub, b_ub=np.zeros(n), A_eq=A_eq, b_eq=np.array([1.0]),
                          bounds=[(None, None)] + [(1e-5, 1.0)] * n, method="highs")
            if res.success and res.x[0] > best:
                best = float(res.x[0])
                best_w = res.x[1:]
                if best > 1e-6:
                    return best, best_w, z
        return best, best_w, None

    # Test G9, N3, and 400 random graphs (plus G9^op!)
    G9_op = [[G9[j][i] for j in range(9)] for i in range(9)]
    alpha_hits = 0
    for name, g in [("G9", G9), ("G9_op", G9_op), ("N3", n3)]:
        b, bw, bz = attack_alpha_half(g, trials=150)
        print(f"  {name:10s}: max_w mu^(alpha=0.5) >= {b:+.6f}")
        if b > 1e-6:
            alpha_hits += 1
            val_all = solve_dual_detailed(g, bw, "all")["val"]
            print(f"    -> ALPHA=0.5 FAILS!! mu^(0.5)={b:+.6f} while full mu(all)={val_all:+.6f}!")
    for k in range(250):
        n = rng.choice([7, 8, 9, 10, 11])
        g = random_c3_free_subset(n, rng.uniform(0.75, 1.0), rng)
        if not is_strongly_connected(g):
            continue
        b, bw, bz = attack_alpha_half(g, trials=60)
        if b > 1e-6:
            alpha_hits += 1
            val_all = solve_dual_detailed(g, bw, "all")["val"]
            print(f"  [ALPHA=0.5 FAIL!] n={n} k={k}: mu^(0.5)={b:+.6f} | mu(all)={val_all:+.6f}")
            # Also check ALL alpha in {0.1..0.9} on this (g, bw)
            vals_a = [round(solve_alpha_split(g, bw, a)[0], 5) for a in [0.0, 0.25, 0.5, 0.75, 1.0]]
            print(f"     alpha=[0, .25, .5, .75, 1.0] -> {vals_a}")
            if alpha_hits >= 5:
                break
    print(f"  Total alpha=0.5 failures found: {alpha_hits}")

    print("\n" + "=" * 82)
    print("PART 3: TESTING CANDIDATE MEASURES p(A, w) ON 25 DIVERSE GRAPHS")
    print("=" * 82)
    c4 = circulant(4, [1])
    c5 = circulant(5, [1])
    c7 = circulant(7, [1, 2])
    n2 = circulant(8, [1, 3])
    t2 = [[0, 1], [0, 0]]
    g6_obs = [[0] * 6 for _ in range(6)]
    for i, row in enumerate([[0, 1, 2], [1, 2, 3], [2, 3, 4], [3, 4], [4, 5], [0, 1, 5]]):
        for j in row:
            if j != i:
                g6_obs[i][j] = 1

    bench = [
        ("C4_asym", c4, np.array([1, 2, 4, 8], float) / 15),
        ("C5_asym", c5, np.array([1, 2, 3, 5, 7], float) / 18),
        ("Circ7_unit", c7, np.ones(7) / 7),
        ("Circ7_asym", c7, np.array([1, 3, 2, 5, 1, 4, 2], float) / 18),
        ("N2_unit", n2, np.ones(8) / 8),
        ("N2_asym", n2, np.array([1, 2, 3, 1, 4, 2, 5, 2], float) / 20),
        ("N3_t1fail", n3, w_n3_t1),
        ("C4[T2]_asym", lex_blowup(c4, [t2, t2, t2, t2]), np.array([1, 3, 2, 4, 1, 5, 2, 3], float) / 21),
        ("Obs6_unit", g6_obs, np.ones(6) / 6),
        ("Obs6_asym", g6_obs, np.array([3, 1, 4, 2, 1, 5], float) / 16),
        ("G9_t2fail", G9, w9_pos),
    ]
    for k in range(14):
        n = rng.choice([7, 8, 9, 10])
        g = random_c3_free_subset(n, rng.uniform(0.8, 1.0), rng)
        while not is_strongly_connected(g):
            g = random_c3_free_subset(n, rng.uniform(0.8, 1.0), rng)
        w = np.array([math.exp(rng.uniform(-2.0, 2.0)) for _ in range(n)])
        w /= w.sum()
        bench.append((f"randSC_n{n}_{k}", g, w))

    print(f"  {'Case':16s} | {'opt mu':>8s} | {'p=stat(A)':>9s} | {'p=stat(A^T)':>11s} | {'p=M3dual':>9s} | {'p=SNCdual':>9s} | {'|supp(p*)|':>10s}")
    fails = {"statA": 0, "statAT": 0, "M3": 0, "SNC": 0}
    for name, g, w in bench:
        da = solve_dual_detailed(g, w, "all")
        p_sa = markov_stationary(g, w, reverse=False)
        p_sat = markov_stationary(g, w, reverse=True)
        p_m3 = solve_m3_dual(g)
        p_snc = solve_snc_dual(g)
        v_sa = eval_fixed_p_max_z(g, w, p_sa)
        v_sat = eval_fixed_p_max_z(g, w, p_sat)
        v_m3 = eval_fixed_p_max_z(g, w, p_m3)
        v_snc = eval_fixed_p_max_z(g, w, p_snc)
        if v_sa > 1e-6: fails["statA"] += 1
        if v_sat > 1e-6: fails["statAT"] += 1
        if v_m3 > 1e-6: fails["M3"] += 1
        if v_snc > 1e-6: fails["SNC"] += 1
        nsupp = sum(1 for x in da["p"] if x > 1e-5)
        print(f"  {name:16s} | {da['val']:+8.5f} | {v_sa:+9.5f} | {v_sat:+11.5f} | {v_m3:+9.5f} | {v_snc:+9.5f} | {nsupp:10d}")
    print(f"\n  Candidate failures (>0) out of {len(bench)}: {fails}")


if __name__ == "__main__":
    main()
