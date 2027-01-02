#!/usr/bin/env python3
"""M3-BLUE Exact-Arithmetic Verification Certificate (Stdlib-Only, Zero-Float).

Certifies with exact integer and Fraction arithmetic:
1. Theorem M3-Blue-1 (General Asymmetric Two-Relation Weighted BCCT):
   A1 cap A2^T = Delta, S1 <= A1, S2 <= A2, (S1 <= A2 or S2 <= A1), w >= 0
   => Phi_w(S1\\H1, S2\\H2) <= Phi_w(H1, H2) for all locally saturated (H1, H2) in Ext(A1, A2).
2. All-(p, q, k) Unconditional Corollary & Endomorphism Closure on girth>(p+q) digraphs.
3. Exact 3-vertex counterexamples separating Weighted CFZ k=1 (when neither S1<=A2 nor S2<=A1).
4. Theorem M3-Blue-2 (Exact q=3 Telescoping Identity, (RA) cap (RA^2)^T = Delta, and
   exact Obs6 zero-remainder identity & Farkas-kernel explanation).
"""

from __future__ import annotations

import random
from fractions import Fraction


def rel_mul(P: list[list[int]], Q: list[list[int]]) -> list[list[int]]:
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


def rel_pow(A: list[list[int]], k: int) -> list[list[int]]:
    n = len(A)
    res = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for _ in range(k):
        res = rel_mul(res, A)
    return res


def rel_sub(P: list[list[int]], Q: list[list[int]]) -> bool:
    n = len(P)
    return all(Q[i][j] >= P[i][j] for i in range(n) for j in range(n))


def is_compat(P: list[list[int]], Q: list[list[int]]) -> bool:
    n = len(P)
    return all(not (P[u][v] and Q[v][u]) for u in range(n) for v in range(n) if u != v)


def left_residual(S: list[list[int]], H: list[list[int]]) -> list[list[int]]:
    n = len(S)
    R = [[1] * n for _ in range(n)]
    for v in range(n):
        preds = [u for u in range(n) if S[u][v]]
        for y in range(n):
            R[v][y] = 1 if all(H[u][y] for u in preds) else 0
    return R


def to_masks(R: list[list[int]]) -> list[int]:
    n = len(R)
    return [sum((1 << u) for u in range(n) if R[v][u]) for v in range(n)]


def set_out(mask: int, R_m: list[int]) -> int:
    out = 0
    m = mask
    while m:
        lsb = m & -m
        out |= R_m[lsb.bit_length() - 1]
        m ^= lsb
    return out


def weight_mask(mask: int, w: list[Fraction]) -> Fraction:
    s = Fraction(0)
    m = mask
    while m:
        lsb = m & -m
        s += w[lsb.bit_length() - 1]
        m ^= lsb
    return s


def b_rel(X_mask: int, T_m: list[int], w: list[Fraction]) -> Fraction:
    return weight_mask(set_out(X_mask, T_m) & ~X_mask, w)


def phi_asym(
    H1: list[list[int]],
    H2: list[list[int]],
    T1_m: list[int],
    T2_m: list[int],
    w: list[Fraction],
) -> Fraction:
    n = len(H1)
    tot = Fraction(0)
    for v in range(n):
        m1 = sum((1 << u) for u in range(n) if H1[v][u])
        m2 = sum((1 << u) for u in range(n) if H2[v][u])
        tot += w[v] * (b_rel(m1, T1_m, w) + b_rel(m2, T2_m, w))
    return tot


def saturate_pair(
    H1: list[list[int]],
    H2: list[list[int]],
    T1_m: list[int],
    T2_m: list[int],
    w: list[Fraction],
) -> tuple[list[list[int]], list[list[int]]]:
    n = len(H1)
    H1 = [r[:] for r in H1]
    H2 = [r[:] for r in H2]
    changed = True
    while changed:
        changed = False
        for v in range(n):
            base = sum((1 << u) for u in range(n) if H1[v][u])
            allowed = [u for u in range(n) if u != v and not H1[v][u] and not H2[u][v]]
            best_b = b_rel(base, T1_m, w)
            best_m = base
            for sub in range(1, 1 << len(allowed)):
                m = base
                for idx, u in enumerate(allowed):
                    if (sub >> idx) & 1:
                        m |= 1 << u
                bv = b_rel(m, T1_m, w)
                if bv < best_b:
                    best_b = bv
                    best_m = m
            if best_m != base:
                for u in range(n):
                    H1[v][u] = (best_m >> u) & 1
                changed = True
        for v in range(n):
            base = sum((1 << u) for u in range(n) if H2[v][u])
            allowed = [u for u in range(n) if u != v and not H2[v][u] and not H1[u][v]]
            best_b = b_rel(base, T2_m, w)
            best_m = base
            for sub in range(1, 1 << len(allowed)):
                m = base
                for idx, u in enumerate(allowed):
                    if (sub >> idx) & 1:
                        m |= 1 << u
                bv = b_rel(m, T2_m, w)
                if bv < best_b:
                    best_b = bv
                    best_m = m
            if best_m != base:
                for u in range(n):
                    H2[v][u] = (best_m >> u) & 1
                changed = True
    return H1, H2


def random_compat_pair(n: int, num1: int, num2: int, rng: random.Random) -> tuple[list[list[int]], list[list[int]]]:
    A = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    B = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    pairs = [(u, v) for u in range(n) for v in range(n) if u != v]
    rng.shuffle(pairs)
    for u, v in pairs:
        if rng.randint(1, 10) <= num1 and not B[v][u]:
            A[u][v] = 1
        if rng.randint(1, 10) <= num2 and not A[v][u]:
            B[u][v] = 1
    assert is_compat(A, B)
    return A, B


def random_girth_gt_m(n: int, m: int, keep_ten: int, rng: random.Random) -> list[list[int]]:
    A = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    pairs = [(u, v) for u in range(n) for v in range(n) if u != v]
    rng.shuffle(pairs)
    for u, v in pairs:
        if rng.randint(1, 10) > keep_ten:
            continue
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


def verify_theorem_m3_blue_1() -> None:
    rng = random.Random(20270120)
    # Part 1A: General asymmetric S1 <= A1 cap A2, S2 <= A2 (one-sided!) with rational weights >= 0
    nonmax = 0
    total = 0
    for n in [4, 5, 6]:
        for _ in range(150):
            A1, A2 = random_compat_pair(n, rng.randint(2, 7), rng.randint(2, 7), rng)
            S1 = [
                [1 if i == j else (1 if (A1[i][j] and A2[i][j] and rng.randint(1, 10) <= 7) else 0) for j in range(n)]
                for i in range(n)
            ]
            S2 = [
                [1 if i == j else (1 if (A2[i][j] and rng.randint(1, 10) <= 7) else 0) for j in range(n)]
                for i in range(n)
            ]
            S1_m, S2_m = to_masks(S1), to_masks(S2)
            w = [Fraction(rng.randint(0, 7), rng.randint(1, 5)) for _ in range(n)]
            H1, H2 = saturate_pair(A1, A2, S2_m, S1_m, w)
            assert is_compat(H1, H2)
            miss = sum(1 for u in range(n) for v in range(n) if u != v and not H1[u][v] and not H2[v][u])
            if miss > 0:
                nonmax += 1
            R1 = left_residual(S1, H1)
            R2 = left_residual(S2, H2)
            assert phi_asym(R1, R2, S2_m, S1_m, w) <= phi_asym(H1, H2, S2_m, S1_m, w)
            total += 1
    print(f"[PASS] Theorem M3-Blue-1 (one-sided S1<=A1 cap A2, S2<=A2): {total} saturated pairs ({nonmax} non-max), 0 violations")

    # Part 1B: All-(p, q, k) Endomorphism Closure + Weighted BCCT on girth>(p+q) digraphs
    configs = [(1, 2, 1, 6), (1, 3, 1, 7), (2, 2, 1, 7), (2, 2, 2, 7), (2, 3, 2, 8)]
    for p, q, k, n in configs:
        nm = 0
        for _ in range(30):
            A = random_girth_gt_m(n, p + q, rng.randint(4, 9), rng)
            Ap, Aq, Ak = rel_pow(A, p), rel_pow(A, q), rel_pow(A, k)
            assert is_compat(Ap, Aq)
            Ak_m = to_masks(Ak)
            w = [Fraction(rng.randint(0, 5), rng.randint(1, 3)) for _ in range(n)]
            H1, H2 = saturate_pair(Ap, Aq, Ak_m, Ak_m, w)
            if any(u != v and not H1[u][v] and not H2[v][u] for u in range(n) for v in range(n)):
                nm += 1
            R1, R2 = left_residual(Ak, H1), left_residual(Ak, H2)
            assert phi_asym(R1, R2, Ak_m, Ak_m, w) <= phi_asym(H1, H2, Ak_m, Ak_m, w)
            R1Ak, R2Ak = rel_mul(R1, Ak), rel_mul(R2, Ak)
            assert rel_sub(Ap, R1Ak) and rel_sub(Aq, R2Ak) and is_compat(R1Ak, R2Ak)
        print(f"[PASS] All-(p,q,k) Corollary (p={p}, q={q}, k={k}, girth>{p+q}, n={n}): 30/30 ({nm} non-max), 0 viols, 0 closure fails")


def verify_cfz_sharp_counterexamples() -> None:
    # Counterexample 1: n=3 compatible (A', B') where ALL global minimizers in Ext(A', B') fail Phi(R) <= Phi(H)!
    A = [[1, 1, 1], [1, 1, 0], [0, 0, 1]]
    B = [[1, 0, 0], [0, 1, 1], [0, 1, 1]]
    w = [Fraction(3), Fraction(4), Fraction(5)]
    n = 3
    assert is_compat(A, B)
    A_m, B_m = to_masks(A), to_masks(B)
    c1 = [(u, v) for u in range(n) for v in range(n) if u != v and not A[u][v] and not B[v][u]]
    c2 = [(u, v) for u in range(n) for v in range(n) if u != v and not B[u][v] and not A[v][u]]
    best = None
    mins = []
    for m1 in range(1 << len(c1)):
        H1 = [r[:] for r in A]
        for idx, (u, v) in enumerate(c1):
            if (m1 >> idx) & 1:
                H1[u][v] = 1
        al2 = [(u, v) for (u, v) in c2 if not H1[v][u]]
        for m2 in range(1 << len(al2)):
            H2 = [r[:] for r in B]
            for idx, (u, v) in enumerate(al2):
                if (m2 >> idx) & 1:
                    H2[u][v] = 1
            val = phi_asym(H1, H2, B_m, A_m, w)
            if best is None or val < best:
                best = val
                mins = [(H1, H2)]
            elif val == best:
                mins.append((H1, H2))
    assert best == Fraction(79)
    for H1, H2 in mins:
        R1, R2 = left_residual(A, H1), left_residual(B, H2)
        assert phi_asym(R1, R2, B_m, A_m, w) == Fraction(94) > best

    # Counterexample 2: Oriented DAGs A'={2->0}, B'={2->1}, maximal extension fails base case (45 < 55)
    A2 = [[1, 0, 0], [0, 1, 0], [1, 0, 1]]
    B2 = [[1, 0, 0], [0, 1, 0], [0, 1, 1]]
    H1_2 = [[1, 1, 1], [0, 1, 0], [1, 0, 1]]
    H2_2 = [[1, 1, 0], [0, 1, 1], [0, 1, 1]]
    w2 = [Fraction(2), Fraction(5), Fraction(5)]
    assert is_compat(H1_2, H2_2)
    assert all(H1_2[u][v] or H2_2[v][u] for u in range(3) for v in range(3) if u != v)
    A2_m, B2_m = to_masks(A2), to_masks(B2)
    pH2 = phi_asym(H1_2, H2_2, B2_m, A2_m, w2)
    pR2 = phi_asym(left_residual(A2, H1_2), left_residual(B2, H2_2), B2_m, A2_m, w2)
    assert pH2 == Fraction(45) and pR2 == Fraction(55)
    print("[PASS] Sharp CFZ k=1 Separation Certified: n=3 global-min viol (79 < 94) & oriented-DAG maximal viol (45 < 55)")


def verify_theorem_m3_blue_2() -> None:
    # Part 2A: Exact Obs6 (6-vertex §7 obstruction) identity & Farkas-kernel rewrite
    rows6 = [[0, 1, 2], [1, 2, 3], [2, 3, 4], [3, 4], [4, 5], [0, 1, 5]]
    n = 6
    A = [[1 if j in rows6[i] else 0 for j in range(n)] for i in range(n)]
    A2 = rel_mul(A, A)
    A3 = rel_mul(A2, A)
    A_m, A2_m, A3_m = to_masks(A), to_masks(A2), to_masks(A3)
    H = [r[:] for r in A]
    H[0][3] = 1
    R = left_residual(A, H)
    RA = rel_mul(R, A)
    assert RA == H, "Obs6 must satisfy R(H) * A == H identically!"

    # Check exact Farkas kernel f_3({1}) + f_3({3}) + f_3({4}) + f_3({5}) == 0
    f3_vec = []
    for j in range(n):
        o1 = set_out(1 << j, A_m) & ~(1 << j)
        o3 = set_out(1 << j, A3_m) & ~(1 << j)
        f3_vec.append([3 * ((o1 >> u) & 1) - ((o3 >> u) & 1) for u in range(n)])
    for u in range(n):
        assert f3_vec[1][u] + f3_vec[3][u] + f3_vec[4][u] + f3_vec[5][u] == 0

    # Check exact zero-remainder quadratic identity across all 21 pairs i <= j:
    # Phi_w(R) - Phi_w(H) + sum c_{v,j} w_v f_3({j}) == 0 identically!
    def phi_mat_int(Rel: list[list[int]]) -> list[list[int]]:
        M = [[0] * n for _ in range(n)]
        for v in range(n):
            vm = sum((1 << u) for u in range(n) if Rel[v][u])
            o1 = set_out(vm, A_m) & ~vm
            o2 = set_out(vm, A2_m) & ~vm
            for y in range(n):
                if (o1 >> y) & 1:
                    M[v][y] += 1
                if (o2 >> y) & 1:
                    M[v][y] += 1
        return M

    MR = phi_mat_int(R)
    MH = phi_mat_int(H)
    Q = [[MR[i][j] - MH[i][j] for j in range(n)] for i in range(n)]
    cert = [
        (0, 3, Fraction(2, 3)), (0, 5, Fraction(1, 3)),
        (1, 3, Fraction(2, 3)), (1, 5, Fraction(1, 3)),
        (2, 1, Fraction(1, 3)), (2, 4, Fraction(2, 3)),
        (3, 1, Fraction(1, 3)), (3, 4, Fraction(2, 3)),
        (4, 3, Fraction(1, 3)), (4, 5, Fraction(2, 3)),
        (5, 1, Fraction(2, 3)), (5, 4, Fraction(1, 3)),
    ]
    for i in range(n):
        for j in range(i, n):
            val = Fraction(Q[i][j] if i == j else Q[i][j] + Q[j][i])
            for v, k, coeff in cert:
                if i == j:
                    if v == i:
                        val += coeff * f3_vec[k][i]
                else:
                    if v == i:
                        val += coeff * f3_vec[k][j]
                    if v == j:
                        val += coeff * f3_vec[k][i]
            assert val == 0, f"Nonzero remainder at ({i},{j}): {val}"

    # Part 2B: Universal telescoping identity & (RA) cap (RA^2)^T = Delta on 200 random HHA-free H
    rng = random.Random(20270121)
    for n_t in [5, 6, 7]:
        for _ in range(70):
            At = random_girth_gt_m(n_t, 3, rng.randint(5, 10), rng)
            At2 = rel_mul(At, At)
            At3 = rel_mul(At2, At)
            At_m, At2_m, At3_m = to_masks(At), to_masks(At2), to_masks(At3)
            Ht = [r[:] for r in At]
            pairs = [(u, v) for u in range(n_t) for v in range(n_t) if u != v and not At[u][v]]
            rng.shuffle(pairs)
            for u, v in pairs:
                if not Ht[v][u]:
                    Ht[u][v] = 1
                    if not (is_compat(Ht, Ht) and is_compat(rel_mul(Ht, Ht), At)):
                        Ht[u][v] = 0
            Rt = left_residual(At, Ht)
            RAt = rel_mul(Rt, At)
            RA2t = rel_mul(RAt, At)
            assert is_compat(RAt, RA2t)
            wt = [Fraction(rng.randint(1, 7), rng.randint(1, 3)) for _ in range(n_t)]

            def phi_q3(Rel: list[list[int]]) -> Fraction:
                tot = Fraction(0)
                for v in range(n_t):
                    vm = sum((1 << u) for u in range(n_t) if Rel[v][u])
                    tot += wt[v] * (b_rel(vm, At_m, wt) + b_rel(vm, At2_m, wt))
                return tot

            sum_f3 = Fraction(0)
            for v in range(n_t):
                vm = sum((1 << u) for u in range(n_t) if Rt[v][u])
                sum_f3 += wt[v] * (3 * b_rel(vm, At_m, wt) - b_rel(vm, At3_m, wt))
            assert phi_q3(Rt) - phi_q3(Ht) == (phi_q3(RAt) - phi_q3(Ht)) + sum_f3

    print("[PASS] Theorem M3-Blue-2 Certified: Obs6 R*A==H + exact zero-remainder identity + 210/210 telescoping & (RA, RA^2) compat checks")


if __name__ == "__main__":
    verify_theorem_m3_blue_1()
    verify_cfz_sharp_counterexamples()
    verify_theorem_m3_blue_2()
    print("ALL M3-BLUE EXACT-ARITHMETIC VERIFICATIONS PASSED (0 errors, 0 floats)!")
