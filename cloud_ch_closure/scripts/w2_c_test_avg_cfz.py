#!/usr/bin/env python3
"""
Wave-2 Mission C (Part C2): Test Average-CFZ Inequality Inspired by New Endomorphism E2!

For reflexive A <= B' with A cap (B')^T = Delta, our new unconditional Endomorphism E2 gives:
  sum_v w_v [ (b_{B'}(v R1 u v A) - b_{B'}(v R1)) + (b_A((v R2) A u v B') - b_A(v R2)) ] >= 0.
At R1 = R2 = Delta, the summand at vertex v is:
  AvgCFZ_gap(v) := w((A B')(v)) + w((B' A)(v)) - 2 w(A(v)) - 2 w(B'(v)) + 2 w_v
                 = [w((A B')^o(v)) - w(A^o(v)) - w((B')^o(v))] + [w((B' A)^o(v)) - w(A^o(v)) - w((B')^o(v))]
                 <= -2 * CFZ_v(A, B'; w).

Question: Can AvgCFZ_gap(v) < 0 hold at EVERY vertex v simultaneously (for some A <= B' in B(A) and w > 0)?
  - If NO: this would be a brand-new strengthening of CFZ k=1 for A <= B'!
  - If YES: we get an exact minimal witness separating E2's set-level bound from singleton AvgCFZ!
Also test WITHOUT A <= B' (general compatible A cap B'^T = Delta), and test if obs6 violates it!
"""

import random
import numpy as np
from scipy.optimize import linprog
from w2_c_weaponize_m3b1 import (
    build_benchmark_graphs,
    circulant_refl,
    rel_mul,
    rel_union,
    rel_compl_refl,
    rel_sub,
    is_compat,
    left_residual,
    phi_w,
    solve_lex_min_cpsat,
)


def check_avg_cfz_lp(A, Bp):
    """
    Check if exists w >= 0, sum w = 1, with AvgCFZ_gap(v) <= -t (t > 0) for all v.
    AvgCFZ_gap(v) = sum_u w_u * (AB'[v,u] + B'A[v,u] - 2*A[v,u] - 2*B'[v,u] + 2*(u==v))
    """
    n = len(A)
    AB = rel_mul(A, Bp)
    BA = rel_mul(Bp, A)
    M = np.zeros((n, n))
    for v in range(n):
        for u in range(n):
            val = AB[v][u] + BA[v][u] - 2 * A[v][u] - 2 * Bp[v][u] + (2 if u == v else 0)
            M[v, u] = float(val)
    # Maximize t s.t. M w + t * 1 <= 0, sum w = 1, w >= 0
    c = np.zeros(n + 1); c[-1] = -1.0
    A_ub = np.hstack([M, np.ones((n, 1))])
    b_ub = np.zeros(n)
    A_eq = np.ones((1, n + 1)); A_eq[0, -1] = 0.0
    b_eq = np.array([1.0])
    bounds = [(0, None)] * n + [(None, None)]
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
    if res.success:
        return -res.fun, res.x[:n]
    return -999.0, None


def main():
    rng = random.Random(20270102)
    print("=== Testing AvgCFZ_gap(v) < 0 for ALL v, with A <= B' and A cap (B')^T = Delta ===")

    # Test on benchmarks + 500 random (A, B') pairs with A <= B' and A cap (B')^T = Delta
    best_t = -1.0
    best_ex = None

    # 1. Benchmark C3-free graphs, random B' between A and A^2 (and between A and cAT)
    graphs = build_benchmark_graphs()
    for name, A in graphs.items():
        n = len(A)
        cAT = rel_compl_refl(A)
        cands = [(u, v) for u in range(n) for v in range(n) if u != v and cAT[u][v] and not A[u][v]]
        for trial in range(40):
            Bp = [r[:] for r in A]
            p = rng.uniform(0.1, 0.9)
            for u, v in cands:
                if rng.random() < p:
                    Bp[u][v] = 1
            t, w = check_avg_cfz_lp(A, Bp)
            if t > best_t:
                best_t = t
                best_ex = (f"{name}_t{trial}", A, Bp, w)

    # 2. Random oriented graphs (allowing C3! Since M3-Blue-1 and E2 only need A <= B' and A cap B'^T = Delta!)
    for trial in range(400):
        n = rng.choice([4, 5, 6, 7, 8])
        A = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                r = rng.random()
                if r < 0.35:
                    A[i][j] = 1
                elif r < 0.70:
                    A[j][i] = 1
        cAT = rel_compl_refl(A)
        cands = [(u, v) for u in range(n) for v in range(n) if u != v and cAT[u][v] and not A[u][v]]
        Bp = [r[:] for r in A]
        p = rng.uniform(0.1, 0.9)
        for u, v in cands:
            if rng.random() < p:
                Bp[u][v] = 1
        t, w = check_avg_cfz_lp(A, Bp)
        if t > best_t:
            best_t = t
            best_ex = (f"rand_n{n}_t{trial}", A, Bp, w)

    # 3. Also test tournaments (obs6 and random tournaments) with A <= B' impossible since cAT == A!
    # Wait: on a tournament A, cAT == A, so A <= B' <= cAT forces B' == A!
    # What about B' <= A on a tournament? That's symmetric: swap A <-> B' (then B' <= A and B' cap A^T = Delta)!
    # Check obs6 with B' <= obs6! (Recall obs6 is a 6v tournament!)
    obs6_tourn = [
        [1, 1, 1, 0, 0, 0],
        [0, 1, 1, 1, 0, 0],
        [0, 0, 1, 1, 1, 0],
        [1, 0, 0, 1, 1, 0],
        [1, 1, 0, 0, 1, 1],
        [1, 1, 1, 1, 0, 1],
    ]
    # Note: for B' <= obs6_tourn, B' cap obs6_tourn^T = Delta!
    # Swap roles: A_small = B', B_big = obs6_tourn => A_small <= B_big and A_small cap B_big^T = Delta!
    for trial in range(100):
        A_small = [[1 if i == j else 0 for j in range(6)] for i in range(6)]
        p = rng.uniform(0.2, 0.8)
        for i in range(6):
            for j in range(6):
                if i != j and obs6_tourn[i][j] and rng.random() < p:
                    A_small[i][j] = 1
        t, w = check_avg_cfz_lp(A_small, obs6_tourn)
        if t > best_t:
            best_t = t
            best_ex = (f"obs6_sub_t{trial}", A_small, obs6_tourn, w)

    print(f"Best violation margin t = max_w min_v (-AvgCFZ_gap(v)): {best_t:+.6f}")
    if best_ex and best_t > 1e-6:
        tag, A, Bp, w = best_ex
        print(f"FOUND VIOLATION on {tag} (n={len(A)})!")
        print(f"  w = {[round(x, 4) for x in w]}")
        print(f"  A  = {A}")
        print(f"  Bp = {Bp}")
        # Check if A is C3-free and if Bp <= A^2
        A2 = rel_mul(A, A)
        print(f"  A is C3-free: {is_compat(A, A2)}, Bp <= A^2: {rel_sub(Bp, A2)}")
        # Also test C3-free + Bp <= A^2 specifically!
        best_c3_t = -1.0
        best_c3_ex = None
        for name, A0 in graphs.items():
            n0 = len(A0)
            A02 = rel_mul(A0, A0)
            cands = [(u, v) for u in range(n0) for v in range(n0) if A02[u][v] and not A0[u][v]]
            for trial in range(100):
                Bp0 = [r[:] for r in A0]
                p = rng.uniform(0.1, 0.9)
                for u, v in cands:
                    if rng.random() < p:
                        Bp0[u][v] = 1
                t0, w0 = check_avg_cfz_lp(A0, Bp0)
                if t0 > best_c3_t:
                    best_c3_t = t0
                    best_c3_ex = (f"{name}_t{trial}", A0, Bp0, w0)
        print(f"\n  Specifically for C3-free A <= Bp <= A^2: best t = {best_c3_t:+.6f}")
        if best_c3_ex and best_c3_t > 1e-6:
            tag, A, Bp, w = best_c3_ex
            print(f"  FOUND C3-FREE A<=Bp<=A^2 VIOLATION on {tag}!")
            print(f"    w = {[round(x, 4) for x in w]}")
            print(f"    Bp = {Bp}")
    else:
        print("ZERO VIOLATIONS FOUND ACROSS ALL 800+ TESTS! AvgCFZ_gap >= 0 SURVIVED?!")


if __name__ == "__main__":
    main()
