#!/usr/bin/env python3
"""5-second microscope testing:
  1. z-weighted median order (and variants) at the last vertex v_n for m=1 (B subset E(T)),
     m=2 (B_1 subset B_2), and general z in [0, 1]^E on obs6, obs6^op (with w=[14,9,4,3,11,4]!),
     T11_reg, and random tournaments!
  2. Exact structure of `factT2` solutions (p, h, f_1) on obs6^op (w=[14,9,4,3,11,4]) and
     obs6^op[obs6, 1^5] (where BOTH T1_only & T2_only fail!).
"""

from __future__ import annotations

import itertools
import math
import random
import time

import numpy as np

from w4_m1a_tourn_census import build_obs6, build_T11_reg, lex_blowup, solve_tourn_univ


def eval_tourn_rows(A: np.ndarray, w: np.ndarray, z: np.ndarray) -> np.ndarray:
    """Exact univCFZRow(A, w, z, i) for a tournament A and matrix z (z[a,b] on a->b)."""
    n = A.shape[0]
    rows = np.zeros(n)
    for i in range(n):
        pos = 0.0
        neg = 0.0
        for b in range(n):
            if b != i and A[i, b] == 1:
                pos += w[b] * z[i, b]
        for k in range(n):
            if k != i and A[k, i] == 1:
                mx = 0.0
                for x in range(n):
                    if x != i and x != k and A[i, x] == 1 and A[x, k] == 1:
                        v = max(z[i, x], z[x, k])
                        if v > mx:
                            mx = v
                neg += w[k] * mx
        rows[i] = pos - neg
    return rows


def best_median_order_exact(n: int, M: np.ndarray) -> tuple[float, list[int]]:
    """Exact max-weight linear ordering maximizing sum_{a < b} M[pi[a], pi[b]] via Held-Karp DP (n <= 15)."""
    # dp[mask] = max score of ordering vertices in mask
    dp = np.full(1 << n, -1e30)
    parent = np.full(1 << n, -1, dtype=int)
    dp[0] = 0.0
    # Precompute row sums? For adding v at the END of mask, gain is sum_{u in mask} M[u, v]
    for mask in range(1, 1 << n):
        best_val = -1e30
        best_v = -1
        for v in range(n):
            if (mask >> v) & 1:
                prev = mask ^ (1 << v)
                gain = 0.0
                for u in range(n):
                    if (prev >> u) & 1:
                        gain += M[u, v]
                val = dp[prev] + gain
                if val > best_val:
                    best_val = val
                    best_v = v
        dp[mask] = best_val
        parent[mask] = best_v
    order = []
    cur = (1 << n) - 1
    while cur:
        v = int(parent[cur])
        order.append(v)
        cur ^= 1 << v
    order.reverse()
    return float(dp[(1 << n) - 1]), order


def test_median_orders():
    print("=" * 88)
    print("MICROSCOPE 1: z-WEIGHTED MEDIAN ORDERS AT LAST VERTEX v_n")
    print("=" * 88)
    rng = random.Random(20270450)
    obs6 = build_obs6()
    obs6_op = obs6.T.copy()
    w_op = np.array([14.0, 9.0, 4.0, 3.0, 11.0, 4.0])
    T11 = build_T11_reg()
    w_t11 = np.array([7.0] + [1.0] * 10)
    I1 = np.array([[1]], dtype=int)
    G11 = lex_blowup(obs6_op, [obs6, I1, I1, I1, I1, I1])
    w_g11 = np.array([14*14, 14*9, 14*4, 14*3, 14*11, 14*4, 45*9, 45*4, 45*3, 45*11, 45*4], dtype=float)

    # Candidate weight matrices M[u, v] for linear ordering (u before v):
    #   M1: w[u] * w[v] * A[u, v] * z[u, v]            (symmetric weighted z)
    #   M2: w[v] * A[u, v] * z[u, v]                   (out-weighted z)
    #   M3: w[u] * w[v] * A[u, v] * (1 + 10*z[u, v])   (T + heavy z)
    #   M4: w[u] * w[v] * A[u, v] * (z[u, v] + 1e-4)   (z with T tiebreak!)
    #   M5: w[u] * w[v] * (A[u, v] - A[v, u])          (unweighted T median order, ignoring z)
    #   M6: A[u, v] * w[v] * z[u, v] - A[v, u] * w[u] * z[v, u]  (same as M2 up to const!)
    #   M7: w[u] * w[v] * A[u, v] * z[u, v] - ... (Wait: M[u,v] vs M[u,v]-M[v,u] gives identical argmax!)
    modes = [
        ("M1_wwz", lambda A, w, z: np.outer(w, w) * A * z),
        ("M2_wz_col", lambda A, w, z: (A * z) * w[None, :]),
        ("M3_ww_z_tieT", lambda A, w, z: np.outer(w, w) * A * (z + 1e-4)),
        ("M4_wz_tieT", lambda A, w, z: A * (z * w[None, :] + 1e-4 * np.outer(w, w))),
        ("M5_pure_T", lambda A, w, z: np.outer(w, w) * A),
        ("M6_z_plus_T", lambda A, w, z: np.outer(w, w) * A * (1.0 + z)),
    ]

    cases = [
        ("obs6_unif", obs6, np.ones(6)),
        ("obs6op_w", obs6_op, w_op),
        ("T11_unif", T11, np.ones(11)),
        ("T11_w7", T11, w_t11),
        ("G11_both", G11, w_g11),
    ]
    # Add 5 random tournaments on n=7 (unweighted)
    for k in range(5):
        A = np.eye(7, dtype=int)
        for i in range(7):
            for j in range(i + 1, 7):
                if rng.random() < 0.5:
                    A[i, j] = 1
                else:
                    A[j, i] = 1
        cases.append((f"rand7_{k}", A, np.ones(7)))

    for mname, mfn in modes:
        fails_m1 = 0
        fails_m2 = 0
        fails_gen = 0
        tot_m1 = tot_m2 = tot_gen = 0
        worst = (0.0, "")
        for cname, A, w in cases:
            n = A.shape[0]
            # Test 15 binary B (m=1), 15 nested B1 subset B2 (m=2), 20 continuous z in [0,1]
            for kind, n_tr in [("m1", 15), ("m2", 15), ("gen", 20)]:
                for tr in range(n_tr):
                    z = np.zeros((n, n))
                    if kind == "m1":
                        p_on = rng.choice([0.2, 0.4, 0.6, 0.8, 1.0])
                        for i in range(n):
                            for j in range(n):
                                if i != j and A[i, j] and rng.random() < p_on:
                                    z[i, j] = 1.0
                    elif kind == "m2":
                        p1 = rng.uniform(0.1, 0.5)
                        p2 = rng.uniform(p1, 0.95)
                        lam = rng.uniform(0.1, 0.9)
                        for i in range(n):
                            for j in range(n):
                                if i != j and A[i, j]:
                                    r = rng.random()
                                    if r < p1:
                                        z[i, j] = 1.0
                                    elif r < p2:
                                        z[i, j] = lam
                    else:
                        for i in range(n):
                            for j in range(n):
                                if i != j and A[i, j]:
                                    z[i, j] = rng.choice([0.0, rng.random(), 1.0])
                    M = mfn(A, w, z)
                    np.fill_diagonal(M, 0.0)
                    _, order = best_median_order_exact(n, M)
                    vn = order[-1]
                    rows = eval_tourn_rows(A, w, z)
                    val = float(rows[vn])
                    if kind == "m1":
                        tot_m1 += 1
                        if val > 1e-9:
                            fails_m1 += 1
                    elif kind == "m2":
                        tot_m2 += 1
                        if val > 1e-9:
                            fails_m2 += 1
                    else:
                        tot_gen += 1
                        if val > 1e-9:
                            fails_gen += 1
                    if val > worst[0]:
                        worst = (val, f"{cname}/{kind}/v={vn}/min_row={float(np.min(rows)):.3f}")
        print(f"  {mname:15s}: m=1 fails={fails_m1:3d}/{tot_m1} | m=2 fails={fails_m2:3d}/{tot_m2} | "
              f"gen fails={fails_gen:3d}/{tot_gen} | worst={worst[0]:+.4f} ({worst[1]})")


if __name__ == "__main__":
    t0 = time.time()
    test_median_orders()
    print(f"Done in {time.time() - t0:.2f}s.")
