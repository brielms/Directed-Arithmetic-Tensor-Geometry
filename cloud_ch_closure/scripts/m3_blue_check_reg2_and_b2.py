#!/usr/bin/env python3
r"""M3-BLUE Test 3:
1. Inspect the 1/450 closure failure of (R1 A, R2 A^2) in Case 2B (S1=A, S2=A^2).
2. Stress-test Two-Relation Regime II (A <= H1, H1 A <= H2, H1 cap H2^T = Delta)
   with Psi_w(H1, H2) = sum_v w_v w(v H2 A \ v H1) and OpA=(A\H1, A\H2), OpB=(A\H1, H1\H2),
   OpC=(A^2\H2, A\H1) across 200+ girth>3 graphs (n=4..7) with arbitrary weights!
   Also check if Regime II is preserved under (R1 A, R2 A)!
"""

from __future__ import annotations

import random
from fractions import Fraction

from m3_blue_verify_asym_bcct import (
    b_rel,
    is_compat,
    left_residual,
    random_c3_free_refl,
    rel_mul,
    rel_sub,
    saturate_pair,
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


def enumerate_reg2_pairs(A, max_pairs=2000):
    r"""Enumerate Regime II pairs: A <= H1, H1 A <= H2, H1 cap H2^T = Delta.
    Note: H1 A <= H2 and H1 cap H2^T = Delta forces H1 cap (H1 A)^T = Delta, i.e., H1 is HHA-free?
    WAIT: H1 cap (H1 A)^T = Delta <=> no u->H1 v ->H1 w ->A u <=> H1^2 cap A^T = Delta AND H1 cap H1^T = Delta!
    Wait: check! (H1 A)^T(u, v) means v ->H1 w ->A u; together with u ->H1 v, that's u ->H1 v ->H1 w ->A u!
    SO H1 in Regime II IS LITERALLY AN HHA-FREE EXTENSION OF A!!
    And once H1 is chosen, H2 can be ANY relation with H1 A <= H2 <= (V x V) \ (H1^T \ Delta)!
    """
    n = len(A)
    # First find all H1 >= A with H1 cap (H1 A)^T = Delta!
    # Wait: if H1 is oriented and H1^2 cap A^T = Delta, then H1 cap (H1 A)^T = Delta!
    def is_h1_valid(H1):
        H1A = rel_mul(H1, A)
        return is_compat(H1, H1A)

    missing = [(u, v) for u in range(n) for v in range(n) if u != v and not A[u][v]]
    H = [r[:] for r in A]
    cand1 = []
    for u, v in missing:
        H[u][v] = 1
        if is_h1_valid(H):
            cand1.append((u, v))
        H[u][v] = 0

    h1_list = []

    def bt(idx):
        if len(h1_list) >= 400:
            return
        if idx == len(cand1):
            h1_list.append([r[:] for r in H])
            return
        bt(idx + 1)
        u, v = cand1[idx]
        if not H[v][u]:
            H[u][v] = 1
            if is_h1_valid(H):
                bt(idx + 1)
            H[u][v] = 0

    bt(0)
    if len(h1_list) >= 400:
        return None, h1_list

    pairs = []
    for H1 in h1_list:
        H1A = rel_mul(H1, A)
        # Candidate additions to H2 above H1A avoiding H1^T
        c2 = [(u, v) for u in range(n) for v in range(n) if u != v and not H1A[u][v] and not H1[v][u]]
        if len(c2) > 9:
            return None, h1_list
        for m2 in range(1 << len(c2)):
            H2 = [r[:] for r in H1A]
            for idx, (u, v) in enumerate(c2):
                if (m2 >> idx) & 1:
                    H2[u][v] = 1
            pairs.append((H1, H2))
            if len(pairs) >= max_pairs:
                return None, h1_list
    return pairs, h1_list


def main():
    rng = random.Random(20270108)

    # 1. Inspect the closure failure of (R1 A, R2 A^2) in Case 2B
    print("=== PART 1: Checking (R1 A, R2 A^2) closure for S1=A, S2=A^2 ===")
    fails = 0
    for n in [4, 5, 6]:
        for t in range(400):
            A = random_c3_free_refl(n, rng.uniform(0.4, 1.0), rng)
            A2 = rel_mul(A, A)
            A_m, A2_m = to_masks(A), to_masks(A2)
            w = [Fraction(rng.randint(1, 5)) for _ in range(n)]
            H1, H2 = saturate_pair(A, A2, A2_m, A_m, w)
            R1 = left_residual(A, H1)
            R2 = left_residual(A2, H2)
            R1A = rel_mul(R1, A)
            R2A2 = rel_mul(R2, A2)
            if not is_compat(R1A, R2A2):
                fails += 1
                if fails <= 2:
                    print(f"  Failure #{fails} at n={n}:")
                    for u in range(n):
                        for v in range(n):
                            if u != v and R1A[u][v] and R2A2[v][u]:
                                print(f"    Conflict pair (u={u}, v={v}): R1A[{u}][{v}]=1, R2A2[{v}][{u}]=1")
                                print(f"    u R1 = {[x for x in range(n) if R1[u][x]]}, v R2 = {[y for y in range(n) if R2[v][y]]}")
                                print(f"    A rows: {[[j for j in range(n) if A[i][j]] for i in range(n)]}")
                                break
                        else:
                            continue
                        break
    print(f"  Total (R1 A, R2 A^2) compatibility failures out of 1200: {fails}")

    # 2. Check Regime II Psi_w(H1, H2) = sum_v w_v w(v H2 A \ v H1)!
    # WAIT A SECOND! Notice that for ANY fixed H1, w(v H2 A \ v H1) = w(v H2 A) - w(v H1) is MONOTONE INCREASING in H2!!
    # HOLD ON!! READ THAT AGAIN!!
    # For FIXED H1, minimizing w(v H2 A) - w(v H1) over H2 >= H1 A ALWAYS SETS H2 = H1 A!!
    # AND AT H2 = H1 A:
    #   w(v H2 A \ v H1) = w(v H1 A^2 \ v H1) = b_2(v H1)!!
    print("\n=== PART 2: Stress-Testing Regime II Psi_w(H1, H2) = sum_v w_v w(v H2 A \\ v H1) ===")
    print("  NOTE: At H2 = H1 A (the minimal H2 for fixed H1!), Psi_w(H1, H1 A) = sum_v w_v b_2(v H1)!")
    print("  Let's test BOTH arbitrary weights w > 0 AND OpA=(A\\H1, A\\H2) vs OpB=(A\\H1, H1\\H2)!")

    # Test on 6v obs AND 200 random girth>3 graphs (n=4..7) with arbitrary w > 0!
    viols_opA_min = 0
    viols_opA_allmin = 0
    viols_opB_min = 0
    viols_opA_reg2_closure = 0
    viols_opB_reg2_closure = 0
    tested = 0

    graphs = []
    rows6 = [[0, 1, 2], [1, 2, 3], [2, 3, 4], [3, 4], [4, 5], [0, 1, 5]]
    A_obs = [[1 if j in rows6[i] else 0 for j in range(6)] for i in range(6)]
    graphs.append(("Obs6", A_obs))
    for n in [5, 6, 7]:
        cnt = 0
        for _ in range(400):
            A = random_c3_free_refl(n, rng.uniform(0.55, 1.0), rng)
            graphs.append((f"rand_n{n}_{cnt}", A))
            cnt += 1
            if cnt >= 60:
                break

    for gname, A in graphs:
        n = len(A)
        A_m = to_masks(A)
        # Just minimize over ALL H1 (since for fixed H1, minimal H2 = H1 A!)
        # Wait: check whether ANY non-minimal H2 can tie with H1 A!
        # Let's check using h1_list!
        def is_h1_valid(H1):
            return is_compat(H1, rel_mul(H1, A))
        missing = [(u, v) for u in range(n) for v in range(n) if u != v and not A[u][v]]
        H = [r[:] for r in A]
        cand1 = []
        for u, v in missing:
            H[u][v] = 1
            if is_h1_valid(H):
                cand1.append((u, v))
            H[u][v] = 0
        if len(cand1) > 14:
            continue
        h1_list = []
        def bt(idx):
            if len(h1_list) >= 300:
                return
            if idx == len(cand1):
                h1_list.append([r[:] for r in H])
                return
            bt(idx + 1)
            u, v = cand1[idx]
            if not H[v][u]:
                H[u][v] = 1
                if is_h1_valid(H):
                    bt(idx + 1)
                H[u][v] = 0
        bt(0)
        if len(h1_list) >= 300 or not h1_list:
            continue

        # Test unit + 3 random weights (including extreme weights!)
        w_list = [[Fraction(1)] * n]
        for _ in range(3):
            w_list.append([Fraction(rng.choice([1, 2, 5, 10, 50])) for _ in range(n)])

        for w in w_list:
            tested += 1
            # For each H1, H2 = H1 A minimizes Psi_w(H1, H2)
            vals = [(psi_reg2(H1, rel_mul(H1, A), A_m, w), H1) for H1 in h1_list]
            mv = min(v for v, _ in vals)
            mins = [H1 for v, H1 in vals if v == mv]

            all_fail_A = True
            any_fail_A = False
            any_fail_B = False
            for H1 in mins:
                H2 = rel_mul(H1, A)
                # OpA: R1 = A \ H1, R2 = A \ H2
                R1 = left_residual(A, H1)
                R2A = left_residual(A, H2)
                # Check if (R1 A, R2A A) is in Regime II: i.e. (R1 A) A <= R2A A!
                if not rel_sub(rel_mul(rel_mul(R1, A), A), rel_mul(R2A, A)) or not is_compat(rel_mul(R1, A), rel_mul(R2A, A)):
                    viols_opA_reg2_closure += 1
                pvA = psi_reg2(R1, R2A, A_m, w)
                if pvA > mv:
                    any_fail_A = True
                else:
                    all_fail_A = False

                # OpB: R1 = A \ H1, R2 = H1 \ H2
                R2B = left_residual(H1, H2)
                if not rel_sub(rel_mul(rel_mul(R1, A), A), rel_mul(R2B, A)) or not is_compat(rel_mul(R1, A), rel_mul(R2B, A)):
                    viols_opB_reg2_closure += 1
                pvB = psi_reg2(R1, R2B, A_m, w)
                if pvB > mv:
                    any_fail_B = True

            if any_fail_A:
                viols_opA_min += 1
                if viols_opA_min <= 3:
                    H1 = mins[0]
                    H2 = rel_mul(H1, A)
                    R1, R2A = left_residual(A, H1), left_residual(A, H2)
                    print(f"  [OpA VIOLATION] {gname}, w={[int(x) for x in w]}: Psi(H1, H1A)={mv}, Psi(A\\H1, A\\(H1A))={psi_reg2(R1, R2A, A_m, w)}, all_fail={all_fail_A}")
            if all_fail_A:
                viols_opA_allmin += 1
            if any_fail_B:
                viols_opB_min += 1
                if viols_opB_min <= 3:
                    H1 = mins[0]
                    H2 = rel_mul(H1, A)
                    R1, R2B = left_residual(A, H1), left_residual(H1, H2)
                    print(f"  [OpB VIOLATION] {gname}, w={[int(x) for x in w]}: Psi(H1, H1A)={mv}, Psi(A\\H1, H1\\(H1A))={psi_reg2(R1, R2B, A_m, w)}")

    print(f"  Tested {tested} (graph, w) instances at Regime II minimizers (H1, H1 A):")
    print(f"    OpA (A\\H1, A\\H2): any_min_viols={viols_opA_min}, all_min_viols={viols_opA_allmin}, reg2_closure_fails={viols_opA_reg2_closure}")
    print(f"    OpB (A\\H1, H1\\H2): any_min_viols={viols_opB_min}, reg2_closure_fails={viols_opB_reg2_closure}")


if __name__ == "__main__":
    main()
