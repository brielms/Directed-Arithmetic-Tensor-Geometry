#!/usr/bin/env python3
r"""M3-BLUE Verification of:
1. Exact Telescoping Identity Phi_w(R) - Phi_w(H) = (Phi_w(RA) - Phi_w(H)) + sum_v w_v f_3(vR; w)
   and the Farkas-Dual / Non-Interior Explanation of the 124/124 Singleton f_3 Certificates!
2. Unconditional (R A) cap (R A^2)^T = Delta for every HHA-free H >= A!
3. All-(p, q, k) Two-Relation Weighted BCCT & Endomorphism Closure on girth>(p+q) digraphs!
"""

from __future__ import annotations

import random
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog

from m3_blue_f3_charging_audit import (
    enumerate_maximal_HHA_extensions,
    is_HHA_free,
    left_residual,
    random_c3_free_refl,
    rel_mul,
    set_out,
    to_masks,
)
from m3_blue_f3_feasible_deep import (
    circulant_refl,
    find_f3_interior_point,
    is_strongly_connected,
)
from m3_blue_verify_asym_bcct import (
    is_compat,
    phi_asym,
    rel_sub,
    saturate_pair,
)


def check_singleton_farkas_dual(A):
    r"""Check if there exists lambda >= 0, sum(lambda) = 1 such that lambda^T M_3 <= 0,
    where (M_3)_{j, u} = 3 * 1[u in N^+(j)] - 1[u in N^{<=3}(j) \ {j}].
    Also check if there exists STRICT w > 0 with M_3 w > 0 (i.e. all f_3({j}; w) > 0)!"""
    n = len(A)
    A2 = rel_mul(A, A)
    A3 = rel_mul(A2, A)
    M3 = np.zeros((n, n))
    for j in range(n):
        for u in range(n):
            if u != j:
                M3[j, u] = 3.0 * A[j][u] - 1.0 * A3[j][u]

    # Dual: find lambda >= 0, sum(lambda) = 1, M3^T lambda <= 0
    res_dual = linprog(
        np.zeros(n),
        A_ub=M3.T,
        b_ub=np.zeros(n),
        A_eq=np.ones((1, n)),
        b_eq=np.array([1.0]),
        bounds=[(0.0, 1.0)] * n,
        method="highs",
    )
    # Primal strict: max t s.t. M3 w >= t * 1, w >= 0.01, sum w = n
    c = np.zeros(n + 1)
    c[n] = -1.0
    A_ub = np.zeros((n, n + 1))
    A_ub[:, :n] = -M3
    A_ub[:, n] = 1.0
    b_ub = np.zeros(n)
    A_eq = np.zeros((1, n + 1))
    A_eq[0, :n] = 1.0
    b_eq = np.array([float(n)])
    res_strict = linprog(
        c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq,
        bounds=[(0.01, float(n))] * n + [(-10.0, 10.0)],
        method="highs",
    )
    max_t = float(res_strict.x[n]) if res_strict.success else -999.0
    return res_dual.success, (res_dual.x if res_dual.success else None), max_t


def test_farkas_explanation():
    print("=== TEST 1: Farkas Dual & Exact Telescoping Identity Check ===")
    rng = random.Random(20270115)

    # Check canonical + random SC f_3-feasible graphs AND ALL random girth>3 graphs (n=4..9)!
    rows6 = [[0, 1, 2], [1, 2, 3], [2, 3, 4], [3, 4], [4, 5], [0, 1, 5]]
    A_obs = [[1 if j in rows6[i] else 0 for j in range(6)] for i in range(6)]
    for name, A in [
        ("C4", circulant_refl(4, [1])),
        ("C5", circulant_refl(5, [1])),
        ("C6", circulant_refl(6, [1])),
        ("Obs6(§7)", A_obs),
        ("Circ7(1,2)", circulant_refl(7, [1, 2])),
    ]:
        ok_d, lam, max_t = check_singleton_farkas_dual(A)
        print(f"  {name:12s}: singleton_Farkas_dual={ok_d}, max_strict_f3_margin={max_t:.6f}, lam={np.round(lam, 3) if lam is not None else None}")

    # Now sweep 200 random SC girth>3 graphs (n=5..9) to check if ANY has strict singleton f_3 > 0
    # AND confirm 100% of f_3-feasible SC graphs have singleton Farkas dual!
    strict_found = 0
    f3_feas_total = 0
    f3_feas_dual_ok = 0
    tele_mismatches = 0
    ra_ra2_compat_fails = 0
    hha_checked = 0

    for n, trials in [(5, 60), (6, 80), (7, 80), (8, 80), (9, 60)]:
        for _ in range(trials):
            A = random_c3_free_refl(n, rng.uniform(0.5, 1.0), rng)
            ok_d, lam, max_t = check_singleton_farkas_dual(A)
            if max_t > 1e-6:
                strict_found += 1
            if is_strongly_connected(A) and n <= 8:
                w0, _, _, A_m, A2_m, A3_m = find_f3_interior_point(A)
                if w0 is not None:
                    f3_feas_total += 1
                    if ok_d:
                        f3_feas_dual_ok += 1

            # Also verify exact telescoping identity & (RA) cap (RA^2)^T = Delta on a random HHA-free H!
            if n <= 7:
                H = [r[:] for r in A]
                pairs = [(u, v) for u in range(n) for v in range(n) if u != v and not A[u][v]]
                rng.shuffle(pairs)
                for u, v in pairs:
                    if not H[v][u]:
                        H[u][v] = 1
                        if not is_HHA_free(H, A):
                            H[u][v] = 0
                R = left_residual(A, H)
                RA = rel_mul(R, A)
                RA2 = rel_mul(RA, A)
                hha_checked += 1
                if not is_compat(RA, RA2):
                    ra_ra2_compat_fails += 1

                # Exact Fraction telescoping check: Phi(R) - Phi(H) == (Phi(RA) - Phi(H)) + sum w_v f_3(vR)
                A2 = rel_mul(A, A)
                A3 = rel_mul(A2, A)
                A_m, A2_m, A3_m = to_masks(A), to_masks(A2), to_masks(A3)
                w = [Fraction(rng.randint(1, 7)) for _ in range(n)]

                def w_mask(mask):
                    s = Fraction(0)
                    for u in range(n):
                        if (mask >> u) & 1:
                            s += w[u]
                    return s

                def phi_q3(Rel):
                    tot = Fraction(0)
                    for v in range(n):
                        vm = sum((1 << u) for u in range(n) if Rel[v][u])
                        tot += w[v] * (w_mask(set_out(vm, A_m) & ~vm) + w_mask(set_out(vm, A2_m) & ~vm))
                    return tot

                sum_f3_R = Fraction(0)
                for v in range(n):
                    vm = sum((1 << u) for u in range(n) if R[v][u])
                    f3_v = 3 * w_mask(set_out(vm, A_m) & ~vm) - w_mask(set_out(vm, A3_m) & ~vm)
                    sum_f3_R += w[v] * f3_v

                lhs = phi_q3(R) - phi_q3(H)
                rhs = (phi_q3(RA) - phi_q3(H)) + sum_f3_R
                if lhs != rhs:
                    tele_mismatches += 1

    print(f"  Random girth>3 graphs (n=5..9): strict singleton f_3>0 found = {strict_found}")
    print(f"  SC f_3-feasible graphs (n=5..8): singleton Farkas dual exists = {f3_feas_dual_ok}/{f3_feas_total}")
    print(f"  HHA-free extensions checked ({hha_checked}): (RA, RA^2)_compat_fails = {ra_ra2_compat_fails}, telescoping mismatches = {tele_mismatches}")


def random_girth_gt_m_refl(n, m, p_keep, rng):
    r"""Build a reflexive relation with no nontrivial closed walk of length <= m (girth > m)."""
    A = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    pairs = [(u, v) for u in range(n) for v in range(n) if u != v]
    rng.shuffle(pairs)
    for u, v in pairs:
        if rng.random() > p_keep:
            continue
        # Check if v can reach u in <= m - 1 steps in current A
        reach = {v}
        for _ in range(m - 1):
            nxt = set(reach)
            for x in reach:
                for y in range(n):
                    if A[x][y]:
                        nxt.add(y)
            reach = nxt
        if u not in reach:
            A[u][v] = 1
    return A


def rel_pow(A, k):
    n = len(A)
    res = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for _ in range(k):
        res = rel_mul(res, A)
    return res


def test_all_pqk():
    print("\n=== TEST 2: All-(p, q, k) Two-Relation Weighted BCCT & Endomorphism Closure ===")
    rng = random.Random(20270116)
    configs = [
        (1, 2, 1, 6),  # girth > 3, (A, A^2), k=1
        (1, 3, 1, 7),  # girth > 4, (A, A^3), k=1
        (2, 2, 1, 7),  # girth > 4, (A^2, A^2), k=1
        (2, 2, 2, 7),  # girth > 4, (A^2, A^2), k=2
        (2, 3, 2, 8),  # girth > 5, (A^2, A^3), k=2
    ]
    for p, q, k, n in configs:
        viols = 0
        closure_fails = 0
        nonmax = 0
        trials = 40
        for _ in range(trials):
            A = random_girth_gt_m_refl(n, p + q, rng.uniform(0.4, 0.9), rng)
            Ap = rel_pow(A, p)
            Aq = rel_pow(A, q)
            Ak = rel_pow(A, k)
            assert is_compat(Ap, Aq), f"Girth check failed for ({p},{q})"
            Ak_m = to_masks(Ak)
            w = [Fraction(rng.randint(0, 5)) for _ in range(n)]
            H1, H2 = saturate_pair(Ap, Aq, Ak_m, Ak_m, w)
            miss = sum(1 for u in range(n) for v in range(n) if u != v and not H1[u][v] and not H2[v][u])
            if miss > 0:
                nonmax += 1
            R1 = left_residual(Ak, H1)
            R2 = left_residual(Ak, H2)
            pH = phi_asym(H1, H2, Ak_m, Ak_m, w)
            pR = phi_asym(R1, R2, Ak_m, Ak_m, w)
            if pR > pH:
                viols += 1
            R1Ak = rel_mul(R1, Ak)
            R2Ak = rel_mul(R2, Ak)
            if not (rel_sub(Ap, R1Ak) and rel_sub(Aq, R2Ak) and is_compat(R1Ak, R2Ak)):
                closure_fails += 1
        print(f"  (p={p}, q={q}, k={k}, girth>{p+q}, n={n}): trials={trials} (nonmax={nonmax:2d}), BCCT_viols={viols}, closure_fails={closure_fails}")


if __name__ == "__main__":
    test_farkas_explanation()
    test_all_pqk()
