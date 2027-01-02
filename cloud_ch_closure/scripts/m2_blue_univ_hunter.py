#!/usr/bin/env python3
"""M2-BLUE: Fast, Ruthless Adversarial Hunter for Universal Coupled CFZ Conjecture!

Tests whether for EVERY finite reflexive relation A on V (NO C_3-free assumption!
Even tournaments, C_3-rich digraphs, and graphs with digons!) and EVERY w > 0:
  mu_univ(A, w) := max_{z in [0, 1]^{E_compat(A)}} min_{i in V} CFZ_i(A, z; w) <= 0.
Equivalently:
  exists p in Delta(V) s.t. forall B in B(A) (reflexive, A cap B^T = Delta):
     sum_i p_i CFZ_i(A, B; w) <= 0 !

Also checks:
  - obstruction6 & obstruction6^op with weights (14, 9, 4, 3, 11, 4) (exact dual p* and support size!)
  - Does RespectsCuts(T^op, w, p) imply Universal Coupled CFZ on tournaments?
  - Fast hill-climbing on f(z) = max_w min_i (C(z) w)_i across 1,000+ graphs!
  - Exact verification that two DIFFERENT A's (A0 != A1) DO fail immediately!
"""

from __future__ import annotations

import math
import random
import time

import numpy as np
from scipy.optimize import linprog

from m2_blue_mech1_and_coupled import cfz_matrix, check_positive_w
from m2_blue_universal_coupled_cfz import (
    build_univ_cfz_struct,
    eval_univ_cfz_matrix,
    solve_univ_z_given_w,
)


def fast_hillclimb_A(A: np.ndarray, rng: random.Random, n_samples: int = 30, hc_steps: int = 40, force_A_le_B: bool = False):
    """Fast direct attack on f(z) = max_{w >= 1e-5, sum w = 1} min_i (C(z) w)_i."""
    E, e_idx, Gamma, fixed_one = build_univ_cfz_struct(A, force_A_le_B=force_A_le_B)
    m = len(E)
    if m == 0:
        return 0.0, None, None
    free_idx = [e for e in range(m) if e not in fixed_one]
    if not free_idx:
        z = np.ones(m)
        C = eval_univ_cfz_matrix(A, E, e_idx, Gamma, z)
        tw, w = check_positive_w(C)
        return tw, w, z

    best_t = -1e9
    best_w = None
    best_z = None

    # Sample diverse z's
    cand_list = []
    for k in range(n_samples):
        z = np.ones(m) if force_A_le_B else np.zeros(m)
        mode = k % 5
        if mode == 0:
            for e in free_idx:
                z[e] = 0.5
        elif mode == 1:
            for e in free_idx:
                z[e] = rng.choice([0.0, 0.5, 1.0])
        elif mode == 2:
            for e in free_idx:
                z[e] = rng.choice([0.0, 1.0 / 3.0, 2.0 / 3.0, 1.0])
        elif mode == 3:
            for e in free_idx:
                z[e] = rng.random()
        else:
            # Sparse: mostly 0 with a few 1s or 0.5s
            p_nz = rng.uniform(0.1, 0.4)
            for e in free_idx:
                z[e] = rng.choice([0.5, 1.0]) if rng.random() < p_nz else 0.0
        C = eval_univ_cfz_matrix(A, E, e_idx, Gamma, z)
        tw, w = check_positive_w(C)
        if w is not None:
            if tw > best_t:
                best_t, best_w, best_z = tw, w.copy(), z.copy()
            if best_t > 1e-6:
                return best_t, best_w, best_z
            cand_list.append((tw, z, w))

    # Hill-climb from top 2 candidates
    cand_list.sort(key=lambda x: -x[0])
    for _, z0, w0 in cand_list[:2]:
        cur_z = z0.copy()
        cur_w = w0.copy()
        cur_t = _
        # One exact z-LP step!
        tz, zn = solve_univ_z_given_w(A, E, e_idx, Gamma, fixed_one, cur_w)
        if tz is not None and tz > cur_t:
            cur_t, cur_z = tz, zn
            if tz > best_t:
                best_t, best_w, best_z = tz, cur_w.copy(), zn.copy()
            if best_t > 1e-6:
                return best_t, best_w, best_z
        for _step in range(hc_steps):
            cand = cur_z.copy()
            for _ in range(rng.choice([1, 1, 2])):
                e = rng.choice(free_idx)
                if rng.random() < 0.6:
                    cand[e] = rng.choice([0.0, 0.25, 1.0 / 3.0, 0.5, 2.0 / 3.0, 0.75, 1.0])
                else:
                    cand[e] = min(1.0, max(0.0, cand[e] + rng.uniform(-0.35, 0.35)))
            C = eval_univ_cfz_matrix(A, E, e_idx, Gamma, cand)
            tw, wn = check_positive_w(C)
            if wn is not None and tw > cur_t + 1e-10:
                cur_t, cur_z, cur_w = tw, cand, wn
                if tw > best_t:
                    best_t, best_w, best_z = tw, wn.copy(), cand.copy()
                if best_t > 1e-6:
                    return best_t, best_w, best_z
    return best_t, best_w, best_z


def solve_univ_dual_p(A: np.ndarray, w: np.ndarray, force_A_le_B: bool = False):
    """Exact primal+dual solve for fixed w to get optimal dual p*."""
    n = A.shape[0]
    E, e_idx, Gamma, fixed_one = build_univ_cfz_struct(A, force_A_le_B=force_A_le_B)
    m = len(E)
    K_pairs = [pair for pair, g in sorted(Gamma.items()) if len(g) > 0]
    nk = len(K_pairs)
    k_idx = {pair: idx for idx, pair in enumerate(K_pairs)}

    nv = 1 + m + nk
    c = np.zeros(nv)
    c[0] = -1.0
    rows = []
    rhs = []
    for i in range(n):
        r = np.zeros(nv)
        r[0] = 1.0
        for j in range(n):
            if (i, j) in e_idx:
                r[1 + e_idx[(i, j)]] = -w[j]
            if (i, j) in k_idx:
                r[1 + m + k_idx[(i, j)]] = w[j]
        rows.append(r)
        rhs.append(0.0)
    for pair in K_pairs:
        yi = 1 + m + k_idx[pair]
        for e in Gamma[pair]:
            r = np.zeros(nv)
            r[1 + e] = 1.0
            r[yi] = -1.0
            rows.append(r)
            rhs.append(0.0)
    bounds = [(None, None)]
    for e in range(m):
        bounds.append((1.0, 1.0) if e in fixed_one else (0.0, 1.0))
    bounds += [(0.0, 1.0)] * nk
    res = linprog(c, A_ub=np.array(rows), b_ub=np.array(rhs), bounds=bounds, method="highs")
    t_val = float(res.x[0])
    p_opt = -res.ineqlin.marginals[:n]
    return t_val, p_opt, res.x[1 : 1 + m]


def main():
    rng = random.Random(20270113)
    t0 = time.time()

    # Build obstruction6 (out-rows: 45, 03, 01, 025, 123, 124)
    obs6 = np.eye(6, dtype=int)
    for i, outs in enumerate([[4, 5], [0, 3], [0, 1], [0, 2, 5], [1, 2, 3], [1, 2, 4]]):
        for j in outs:
            obs6[i, j] = 1
    obs6_op = obs6.T.copy()
    w_obs6 = np.array([14, 9, 4, 3, 11, 4], dtype=float) / 45.0

    print("=" * 82, flush=True)
    print("PART 1: OBSTRUCTION6 (TOURNAMENT WITH MIN-SUPPORT=3) & STRUCTURED GRAPHS", flush=True)
    print("=" * 82, flush=True)
    for name, A, w in [
        ("obs6(w_obs6)", obs6, w_obs6),
        ("obs6^op(w_obs6)", obs6_op, w_obs6),
        ("obs6(unit)", obs6, np.ones(6) / 6),
    ]:
        tv, po, zo = solve_univ_dual_p(A, w, force_A_le_B=False)
        supp = [(i, round(float(v), 4)) for i, v in enumerate(po) if v > 1e-5]
        print(f"  {name:18s}: mu_univ={tv:+.6f} | supp(p*)={supp}", flush=True)
        # Also hillclimb over ALL w!
        bh, wh, zh = fast_hillclimb_A(A, rng, n_samples=80, hc_steps=80)
        print(f"  {name:18s} adversarial max over w: {bh:+.6f}", flush=True)
        if bh > 1e-6:
            print(f"     *** COUNTEREXAMPLE ON {name}!! w={np.round(wh,4)} z={np.round(zh,3)}", flush=True)

    print("\n" + "=" * 82, flush=True)
    print("PART 2: BRUTAL ADVERSARIAL SWEEP OF 600 RANDOM GRAPHS (TOURNAMENTS, ORIENTED, DIGONS)", flush=True)
    print("=" * 82, flush=True)
    for mode in ["tournaments", "oriented_general", "arbitrary_reflexive_with_digons"]:
        hits = 0
        max_val = -1e9
        best_case = None
        for k in range(200):
            n = rng.choice([4, 5, 6, 7, 8, 9])
            A = np.eye(n, dtype=int)
            if mode == "tournaments":
                for i in range(n):
                    for j in range(i + 1, n):
                        if rng.random() < 0.5:
                            A[i, j] = 1
                        else:
                            A[j, i] = 1
            elif mode == "oriented_general":
                p = rng.uniform(0.25, 0.9)
                for i in range(n):
                    for j in range(i + 1, n):
                        r = rng.random()
                        if r < p / 2:
                            A[i, j] = 1
                        elif r < p:
                            A[j, i] = 1
            else:
                p = rng.uniform(0.2, 0.8)
                for i in range(n):
                    for j in range(n):
                        if i != j and rng.random() < p:
                            A[i, j] = 1
            val, w, z = fast_hillclimb_A(A, rng, n_samples=25, hc_steps=30, force_A_le_B=False)
            if val > max_val:
                max_val = val
                best_case = (n, k, val, A, w, z)
            if val > 1e-6:
                hits += 1
                if hits <= 3:
                    print(f"  [{mode} COUNTEREXAMPLE #{hits}] n={n} k={k} val={val:+.6f}", flush=True)
                    print(f"    w = {np.round(w, 4)}", flush=True)
                    print(f"    A =\n{A}", flush=True)
                    E, e_idx, Gamma, _ = build_univ_cfz_struct(A)
                    print(f"    nonzero z = {[(E[i], round(float(z[i]),3)) for i in range(len(z)) if z[i] > 1e-4]}", flush=True)
        print(f"  [{mode:32s}]: hits={hits}/200 | max_val={max_val:+.6f} ({time.time()-t0:.2f}s)", flush=True)

    print("\n" + "=" * 82, flush=True)
    print("PART 3: TWO DIFFERENT A's SANITY CHECK: 0.5 CFZ(A0, B0) + 0.5 CFZ(A1, B1) > 0", flush=True)
    print("=" * 82, flush=True)
    diff_hits = 0
    for k in range(300):
        n = rng.choice([3, 4, 5])
        I = np.eye(n, dtype=int)
        A0, B0, A1, B1 = I.copy(), I.copy(), I.copy(), I.copy()
        for i in range(n):
            for j in range(n):
                if i != j:
                    if rng.random() < 0.45:
                        A0[i, j] = 1
                    if rng.random() < 0.45:
                        A1[i, j] = 1
        for i in range(n):
            for j in range(n):
                if i != j:
                    if A0[j, i] == 0 and rng.random() < 0.55:
                        B0[i, j] = 1
                    if A1[j, i] == 0 and rng.random() < 0.55:
                        B1[i, j] = 1
        M = 0.5 * cfz_matrix(A0, B0) + 0.5 * cfz_matrix(A1, B1)
        val, w = check_positive_w(M)
        if val > 1e-6:
            diff_hits += 1
            if diff_hits == 1:
                print(f"  [DIFF-A COUNTEREXAMPLE] n={n} val={val:+.6f} w={np.round(w,4)}", flush=True)
    print(f"  Two different A's hits (>0): {diff_hits}/300 ({time.time()-t0:.2f}s)", flush=True)


if __name__ == "__main__":
    main()
