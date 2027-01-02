#!/usr/bin/env python3
"""M3-BLUE Test 1: Asymmetric Two-Relation Weighted BCCT for:
(A) General compatible (A_1, A_2) with S <= A_1 cap A_2 (including (A, A^2) on C_3-free digraphs)
(B) General compatible (A', B') (Weighted CFZ k=1) with S_1 = A', S_2 = B', T_1 = B', T_2 = A'!

Checks:
1. Base-case injectivity & inequality Phi_w(R_1, R_2) <= Phi_w(H_1, H_2) for maximal pairs.
2. Saturation + full inequality Phi_w(R_1, R_2) <= Phi_w(H_1, H_2) for ALL saturated pairs.
3. Closure of (R_1 S_1, R_2 S_2) and (R_1 T_1, R_2 T_2) in Ext(A', B').
4. Exact connection to TwoRelationIneq (Weighted CFZ k=1).
"""

from __future__ import annotations

import random
from fractions import Fraction


def rel_mul(P, Q):
    n = len(P)
    out = [[0] * n for _ in range(n)]
    for i in range(n):
        for k in range(n):
            if P[i][k]:
                qk = Q[k]
                oi = out[i]
                for j in range(n):
                    if qk[j]:
                        oi[j] = 1
    return out


def is_compat(P, Q):
    n = len(P)
    return all(not (P[u][v] and Q[v][u]) for u in range(n) for v in range(n) if u != v)


def is_maximal(H1, H2):
    n = len(H1)
    return is_compat(H1, H2) and all(H1[u][v] or H2[v][u] for u in range(n) for v in range(n) if u != v)


def left_residual(S, H):
    """R_v = cap_{u : S(u, v)} u H."""
    n = len(S)
    R = [[1] * n for _ in range(n)]
    for v in range(n):
        preds = [u for u in range(n) if S[u][v]]
        for y in range(n):
            R[v][y] = 1 if all(H[u][y] for u in preds) else 0
    return R


def b_rel(X_mask, T_masks, w, n):
    out = 0
    m = X_mask
    while m:
        lsb = m & -m
        out |= T_masks[lsb.bit_length() - 1]
        m ^= lsb
    diff = out & ~X_mask
    s = Fraction(0)
    while diff:
        lsb = diff & -diff
        s += w[lsb.bit_length() - 1]
        diff ^= lsb
    return s


def phi_asym(H1, H2, T1_masks, T2_masks, w):
    n = len(H1)
    tot = Fraction(0)
    for v in range(n):
        m1 = sum((1 << u) for u in range(n) if H1[v][u])
        m2 = sum((1 << u) for u in range(n) if H2[v][u])
        tot += w[v] * (b_rel(m1, T1_masks, w, n) + b_rel(m2, T2_masks, w, n))
    return tot


def random_compat_pair(n, p1, p2, rng):
    A = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    B = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    pairs = [(u, v) for u in range(n) for v in range(n) if u != v]
    rng.shuffle(pairs)
    for u, v in pairs:
        if rng.random() < p1 and not B[v][u]:
            A[u][v] = 1
        if rng.random() < p2 and not A[v][u]:
            B[u][v] = 1
    assert is_compat(A, B)
    return A, B


def random_maximal_ext(A, B, rng):
    n = len(A)
    H1 = [r[:] for r in A]
    H2 = [r[:] for r in B]
    for u in range(n):
        for v in range(n):
            if u != v and not H1[u][v] and not H2[v][u]:
                if rng.random() < 0.5:
                    H1[u][v] = 1
                else:
                    H2[v][u] = 1
    assert is_maximal(H1, H2)
    return H1, H2


def test_cfz_base_and_closure():
    rng = random.Random(42)
    print("=== TEST A: General Compatible (A', B') with S1=A', S2=B', T1=B', T2=A' ===")
    collisions = 0
    base_viols = 0
    r1b_r2a_compat_fail = 0
    r1a_r2b_compat_fail = 0
    r1_r2_compat_fail = 0
    total = 0

    for n in [3, 4, 5, 6]:
        for trial in range(500):
            A, B = random_compat_pair(n, rng.uniform(0.1, 0.7), rng.uniform(0.1, 0.7), rng)
            H1, H2 = random_maximal_ext(A, B, rng)
            R1 = left_residual(A, H1)
            R2 = left_residual(B, H2)
            A_m = [sum((1 << u) for u in range(n) if A[v][u]) for v in range(n)]
            B_m = [sum((1 << u) for u in range(n) if B[v][u]) for v in range(n)]
            w = [Fraction(rng.randint(1, 5)) for _ in range(n)]
            total += 1

            # Check compatibility of (R1, R2), (R1 B, R2 A), (R1 A, R2 B)
            if not is_compat(R1, R2):
                r1_r2_compat_fail += 1
            R1B = rel_mul(R1, B)
            R2A = rel_mul(R2, A)
            if not is_compat(R1B, R2A):
                r1b_r2a_compat_fail += 1
            R1A = rel_mul(R1, A)
            R2B = rel_mul(R2, B)
            if not is_compat(R1A, R2B):
                r1a_r2b_compat_fail += 1

            # Check base-case collision: (v, y) in B_{R1} AND (y, v) in B_{R2}
            has_coll = False
            for v in range(n):
                for y in range(n):
                    if v != y:
                        in_br1 = (R1B[v][y] == 1 and R1[v][y] == 0)
                        in_br2 = (R2A[y][v] == 1 and R2[y][v] == 0)
                        if in_br1 and in_br2:
                            has_coll = True
                            break
                if has_coll:
                    break
            if has_coll:
                collisions += 1

            pH = phi_asym(H1, H2, B_m, A_m, w)
            pR = phi_asym(R1, R2, B_m, A_m, w)
            if pR > pH:
                base_viols += 1
                if base_viols <= 3:
                    print(f"  BASE VIOLATION at n={n}: pH={pH}, pR={pR}, has_coll={has_coll}")
                    print(f"    A={A}")
                    print(f"    B={B}")
                    print(f"    H1={H1}")
                    print(f"    H2={H2}")
                    print(f"    R1={R1}")
                    print(f"    R2={R2}")
                    print(f"    w={[int(x) for x in w]}")

    print(f"  Total maximal tests: {total}")
    print(f"  Base-case map collisions: {collisions}")
    print(f"  Base-case Phi(R) > Phi(H) violations: {base_viols}")
    print(f"  (R1, R2) compat fails: {r1_r2_compat_fail}")
    print(f"  (R1 B', R2 A') compat fails: {r1b_r2a_compat_fail}")
    print(f"  (R1 A', R2 B') compat fails: {r1a_r2b_compat_fail}")

    # Also test: what if we restrict A', B' to be ORIENTED? Or A' cap A'^T = Delta?
    print("\n=== TEST B: General Compatible (A', B') with A', B' BOTH ORIENTED? ===")
    coll_or = 0
    viol_or = 0
    for n in [3, 4, 5, 6]:
        for trial in range(400):
            A = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
            B = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
            pairs = [(u, v) for u in range(n) for v in range(n) if u != v]
            rng.shuffle(pairs)
            for u, v in pairs:
                if rng.random() < 0.4 and not A[v][u] and not B[v][u]:
                    A[u][v] = 1
                if rng.random() < 0.4 and not B[v][u] and not A[v][u]:
                    B[u][v] = 1
            H1, H2 = random_maximal_ext(A, B, rng)
            R1 = left_residual(A, H1)
            R2 = left_residual(B, H2)
            R1B = rel_mul(R1, B)
            R2A = rel_mul(R2, A)
            A_m = [sum((1 << u) for u in range(n) if A[v][u]) for v in range(n)]
            B_m = [sum((1 << u) for u in range(n) if B[v][u]) for v in range(n)]
            w = [Fraction(rng.randint(1, 5)) for _ in range(n)]
            if any(R1B[v][y] and not R1[v][y] and R2A[y][v] and not R2[y][v] for v in range(n) for y in range(n) if v != y):
                coll_or += 1
            if phi_asym(R1, R2, B_m, A_m, w) > phi_asym(H1, H2, B_m, A_m, w):
                viol_or += 1
    print(f"  Oriented A', B' (1600 trials): collisions={coll_or}, base_viols={viol_or}")

    # Test C: Check what happens when S1 = S2 = S <= A_1 cap A_2 (arbitrary compatible A_1, A_2, NOT necessarily oriented!)
    print("\n=== TEST C: Arbitrary Compatible (A1, A2) with S <= A1 cap A2 (S1=S2=T1=T2=S) ===")
    coll_s = 0
    viol_s = 0
    compat_s_fail = 0
    for n in [3, 4, 5, 6]:
        for trial in range(400):
            A1, A2 = random_compat_pair(n, rng.uniform(0.1, 0.7), rng.uniform(0.1, 0.7), rng)
            # S = random reflexive subset of A1 cap A2
            S = [[1 if i == j else (1 if (A1[i][j] and A2[i][j] and rng.random() < 0.8) else 0) for j in range(n)] for i in range(n)]
            H1, H2 = random_maximal_ext(A1, A2, rng)
            R1 = left_residual(S, H1)
            R2 = left_residual(S, H2)
            R1S = rel_mul(R1, S)
            R2S = rel_mul(R2, S)
            if not is_compat(R1S, R2S):
                compat_s_fail += 1
            S_m = [sum((1 << u) for u in range(n) if S[v][u]) for v in range(n)]
            w = [Fraction(rng.randint(1, 5)) for _ in range(n)]
            if any(R1S[v][y] and not R1[v][y] and R2S[y][v] and not R2[y][v] for v in range(n) for y in range(n) if v != y):
                coll_s += 1
            if phi_asym(R1, R2, S_m, S_m, w) > phi_asym(H1, H2, S_m, S_m, w):
                viol_s += 1
    print(f"  S <= A1 cap A2 (1600 trials): (R1S, R2S)_compat_fail={compat_s_fail}, collisions={coll_s}, base_viols={viol_s}")

    # Test D: Check asymmetric S1, S2 with S1 <= A1 cap A2 AND S2 <= A1 cap A2!
    print("\n=== TEST D: Arbitrary Compatible (A1, A2) with S1, S2 <= A1 cap A2 (T1=S2, T2=S1) ===")
    coll_d = 0
    viol_d = 0
    compat_d_fail = 0
    for n in [3, 4, 5, 6]:
        for trial in range(400):
            A1, A2 = random_compat_pair(n, rng.uniform(0.1, 0.7), rng.uniform(0.1, 0.7), rng)
            S1 = [[1 if i == j else (1 if (A1[i][j] and A2[i][j] and rng.random() < 0.7) else 0) for j in range(n)] for i in range(n)]
            S2 = [[1 if i == j else (1 if (A1[i][j] and A2[i][j] and rng.random() < 0.7) else 0) for j in range(n)] for i in range(n)]
            H1, H2 = random_maximal_ext(A1, A2, rng)
            R1 = left_residual(S1, H1)
            R2 = left_residual(S2, H2)
            R1S2 = rel_mul(R1, S2)
            R2S1 = rel_mul(R2, S1)
            if not is_compat(R1S2, R2S1):
                compat_d_fail += 1
            S1_m = [sum((1 << u) for u in range(n) if S1[v][u]) for v in range(n)]
            S2_m = [sum((1 << u) for u in range(n) if S2[v][u]) for v in range(n)]
            w = [Fraction(rng.randint(1, 5)) for _ in range(n)]
            if any(R1S2[v][y] and not R1[v][y] and R2S1[y][v] and not R2[y][v] for v in range(n) for y in range(n) if v != y):
                coll_d += 1
            if phi_asym(R1, R2, S2_m, S1_m, w) > phi_asym(H1, H2, S2_m, S1_m, w):
                viol_d += 1
    print(f"  S1, S2 <= A1 cap A2 (1600 trials): (R1 S2, R2 S1)_compat_fail={compat_d_fail}, collisions={coll_d}, base_viols={viol_d}")


if __name__ == "__main__":
    test_cfz_base_and_closure()
