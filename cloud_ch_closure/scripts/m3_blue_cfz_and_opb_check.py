#!/usr/bin/env python3
r"""M3-BLUE Supplementary Check:
1. Adversarial test of Regime II OpB: R1 = A\H1, R2 = H1\(H1 A) with Psi(H1, H2) = sum w_v w(v H2 A \ v H1).
2. Test if ANY alternative residual/objective in Ext(A', B') works unconditionally for Weighted CFZ k=1:
   - Try all 4 combinations of (R1, R2) in {A'\H1, B'\H1, (A'cap B')\H1} x {B'\H2, A'\H2, (A'cap B')\H2}
   - Try objectives b_{A'}(H1)+b_{B'}(H2), b_{B'}(H1)+b_{A'}(H2), b_{A'cup B'}(H1)+b_{A'cup B'}(H2),
     b_{A'cap B'}(H1)+b_{A'cap B'}(H2), etc.
"""

from __future__ import annotations

import random
from fractions import Fraction

from m3_blue_verify_asym_bcct import (
    b_rel,
    is_compat,
    left_residual,
    phi_asym,
    random_c3_free_refl,
    random_compat_pair,
    rel_mul,
    to_masks,
)


def set_out(mask, rel_masks):
    out = 0
    m = mask
    while m:
        lsb = m & -m
        out |= rel_masks[lsb.bit_length() - 1]
        m ^= lsb
    return out


def weight_mask(mask, w):
    s = Fraction(0)
    m = mask
    while m:
        lsb = m & -m
        s += w[lsb.bit_length() - 1]
        m ^= lsb
    return s


def psi_reg2(H1, H2, A_m, w):
    n = len(H1)
    tot = Fraction(0)
    for v in range(n):
        m1 = sum((1 << u) for u in range(n) if H1[v][u])
        m2 = sum((1 << u) for u in range(n) if H2[v][u])
        tot += w[v] * weight_mask(set_out(m2, A_m) & ~m1, w)
    return tot


def test_opb_adversarial():
    print("=== TEST 1: Adversarial Test of Regime II OpB (A\\H1, H1\\(H1 A)) ===")
    rng = random.Random(20270111)
    # Test on ALL HHA-free H1 (not just minimizers!) and on global minimizers H1!
    viols_any_H1 = 0
    viols_min_H1 = 0
    tested_H1 = 0
    tested_min = 0
    for n in [5, 6, 7]:
        for _ in range(150):
            A = random_c3_free_refl(n, rng.uniform(0.45, 1.0), rng)
            A_m = to_masks(A)
            # Sample several HHA-free extensions H1 (including A itself and random greedy maximal ones)
            h1s = [A]
            for _ in range(6):
                H = [r[:] for r in A]
                pairs = [(u, v) for u in range(n) for v in range(n) if u != v and not A[u][v]]
                rng.shuffle(pairs)
                for u, v in pairs:
                    if not H[v][u]:
                        H[u][v] = 1
                        if not is_compat(H, rel_mul(H, A)):
                            H[u][v] = 0
                h1s.append(H)
            for _ in range(3):
                w = [Fraction(rng.choice([1, 2, 10, 100])) for _ in range(n)]
                best_v = None
                best_Hs = []
                for H1 in h1s:
                    tested_H1 += 1
                    H2 = rel_mul(H1, A)
                    vH = psi_reg2(H1, H2, A_m, w)
                    R1 = left_residual(A, H1)
                    R2 = left_residual(H1, H2)
                    vR = psi_reg2(R1, R2, A_m, w)
                    if vR > vH:
                        viols_any_H1 += 1
                        if viols_any_H1 <= 2:
                            print(f"  [OpB viol on arbitrary H1] n={n}, Psi(H1, H1A)={vH}, Psi(R1, H1\\H1A)={vR}, w={[int(x) for x in w]}")
                    if best_v is None or vH < best_v:
                        best_v = vH
                        best_Hs = [H1]
                    elif vH == best_v:
                        best_Hs.append(H1)
                tested_min += 1
                if all(psi_reg2(left_residual(A, H1), left_residual(H1, rel_mul(H1, A)), A_m, w) > best_v for H1 in best_Hs):
                    viols_min_H1 += 1
                    if viols_min_H1 <= 3:
                        H1 = best_Hs[0]
                        H2 = rel_mul(H1, A)
                        print(f"  [OpB viol on best sampled H1] n={n}, Psi(H)={best_v}, Psi(R)={psi_reg2(left_residual(A, H1), left_residual(H1, H2), A_m, w)}")
    print(f"  OpB summary: arbitrary H1 viols={viols_any_H1}/{tested_H1}, best-sampled H1 viols={viols_min_H1}/{tested_min}")


def test_cfz_variants():
    print("\n=== TEST 2: Testing Alternative Objectives/Residuals for Weighted CFZ k=1 ===")
    rng = random.Random(20270112)
    # Test on maximal compatible pairs (H1, H2) in Ext(A', B') for n=3, 4, 5!
    # Candidates: (name, R1_fn, R2_fn, T1_fn, T2_fn)
    def rel_inter(P, Q):
        n = len(P)
        return [[1 if (P[i][j] and Q[i][j]) else 0 for j in range(n)] for i in range(n)]

    def rel_union(P, Q):
        n = len(P)
        return [[1 if (P[i][j] or Q[i][j]) else 0 for j in range(n)] for i in range(n)]

    variants = [
        ("R=(A\\H1, B\\H2), T=(B, A)", lambda A, B, H1, H2: (left_residual(A, H1), left_residual(B, H2), B, A)),
        ("R=(A\\H1, B\\H2), T=(A, B)", lambda A, B, H1, H2: (left_residual(A, H1), left_residual(B, H2), A, B)),
        ("R=(A\\H1, B\\H2), T=(AuB, AuB)", lambda A, B, H1, H2: (left_residual(A, H1), left_residual(B, H2), rel_union(A, B), rel_union(A, B))),
        ("R=(A\\H1, B\\H2), T=(AnB, AnB)", lambda A, B, H1, H2: (left_residual(A, H1), left_residual(B, H2), rel_inter(A, B), rel_inter(A, B))),
        ("R=(AnB\\H1, AnB\\H2), T=(AnB, AnB)", lambda A, B, H1, H2: (left_residual(rel_inter(A, B), H1), left_residual(rel_inter(A, B), H2), rel_inter(A, B), rel_inter(A, B))),
        ("R=(AnB\\H1, B\\H2), T=(B, AnB)", lambda A, B, H1, H2: (left_residual(rel_inter(A, B), H1), left_residual(B, H2), B, rel_inter(A, B))),
        ("R=(A\\H1, AnB\\H2), T=(AnB, A)", lambda A, B, H1, H2: (left_residual(A, H1), left_residual(rel_inter(A, B), H2), rel_inter(A, B), A)),
    ]

    viols = {name: 0 for name, _ in variants}
    total = 0
    for n in [3, 4, 5]:
        for _ in range(300):
            A, B = random_compat_pair(n, rng.uniform(0.2, 0.7), rng.uniform(0.2, 0.7), rng)
            H1 = [r[:] for r in A]
            H2 = [r[:] for r in B]
            for u in range(n):
                for v in range(n):
                    if u != v and not H1[u][v] and not H2[v][u]:
                        if rng.random() < 0.5:
                            H1[u][v] = 1
                        else:
                            H2[v][u] = 1
            w = [Fraction(rng.randint(1, 5)) for _ in range(n)]
            total += 1
            for name, fn in variants:
                R1, R2, T1, T2 = fn(A, B, H1, H2)
                T1_m, T2_m = to_masks(T1), to_masks(T2)
                if phi_asym(R1, R2, T1_m, T2_m, w) > phi_asym(H1, H2, T1_m, T2_m, w):
                    viols[name] += 1
    for name, _ in variants:
        print(f"  {name:36s}: base-case viols = {viols[name]:4d}/{total}")


if __name__ == "__main__":
    test_opb_adversarial()
    test_cfz_variants()
