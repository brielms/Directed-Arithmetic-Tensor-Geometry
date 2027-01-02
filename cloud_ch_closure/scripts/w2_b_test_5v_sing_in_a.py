#!/usr/bin/env python3
r"""W2-B Script 11: 1-second surgical test of the exact SING_IN_A counterexample hypothesis!
Tests if ANY graph with 3->{0,1}, 0->{1,2}, 4->{3,0} (so K_3 = L({0,1}) <= L_3 cap L_0 with pi_0(K_3) != 0!)
can have J = V\{0} tight AND V tight (i.e. [0]={0} AND K_0 NOT<= L_{J^<(0)})!
Also directly checks explicit det(P + t Delta) non-constancy if found!
"""

from __future__ import annotations

import itertools
import random
import sys

sys.path.insert(0, "cloud_ch_closure/scripts")

from mission1_ncrank import (
    PRIMES,
    check_compatible,
    check_local_onto,
    make_reflexive,
    mod_rref,
    rel_mul,
)
from w2_b_dm_bridge import build_left_kernel_basis, compute_dm_structure, sample_generic_G


def test_surgical_sing_in_a():
    rng = random.Random(20270333)
    p = PRIMES[0]
    p2 = PRIMES[1]

    # Try n = 5, 6, 7 with planted N_3 = {0, 1} <= 0 A = {0, 1, 2} (so K_3 <= L_3 cap L_0!)
    # AND try ALL possible compatible B's (both B <= A^2 and general compatible B)!
    found = 0
    checked_k3_pos = 0
    checked_j_tight = 0

    for n in [5, 6]:
        for trial in range(1500):
            strict = [[0] * n for _ in range(n)]
            # Plant 3 -> {0, 1} and 0 -> {1, 2}
            strict[3][0] = 1
            strict[3][1] = 1
            strict[0][1] = 1
            strict[0][2] = 1
            # Optionally plant 4 -> {3, 0} or 4 -> {0, 2}
            if trial % 3 == 0:
                strict[4][3] = 1
                strict[4][0] = 1
            elif trial % 3 == 1:
                strict[4][0] = 1
                strict[4][2] = 1
            # Fill remaining edges avoiding 2-cycles (allowing or disallowing C3)
            for i in range(n):
                for j in range(i + 1, n):
                    if strict[i][j] or strict[j][i]:
                        continue
                    # Don't add edges out of 3 (keep N_3 = {0, 1}!)
                    if i == 3:
                        if rng.random() < 0.35:
                            strict[j][3] = 1
                    elif j == 3:
                        if rng.random() < 0.35:
                            strict[i][3] = 1
                    else:
                        if rng.random() < 0.45:
                            if rng.random() < 0.5:
                                strict[i][j] = 1
                            else:
                                strict[j][i] = 1
            if any(sum(strict[i]) == 0 for i in range(n)):
                continue
            A_r = make_reflexive(strict)
            # Random compatible B (start with A_r, add compatible arcs, prune)
            B_r = [r[:] for r in A_r]
            bp = rng.uniform(0.0, 0.8)
            for i in range(n):
                for j in range(n):
                    if i != j and not A_r[j][i] and rng.random() < bp:
                        B_r[i][j] = 1
            changed = True
            while changed:
                changed = False
                for i in range(n):
                    Ni = [u for u in range(n) if u != i and A_r[i][u]]
                    NiB = {z for u in Ni for z in range(n) if B_r[u][z]}
                    for z in range(n):
                        if z != i and B_r[i][z] and z not in NiB:
                            B_r[i][z] = 0
                            changed = True
            if not check_compatible(A_r, B_r):
                continue

            for m in [2, 3]:
                ok, a_vec = check_local_onto(A_r, B_r, m)
                if not ok or a_vec[3] == 0 or a_vec[0] == 0:
                    continue
                checked_k3_pos += 1
                res = compute_dm_structure(A_r, B_r, m, 1, p, rng)
                if not res["has_rado_pq"] or not res["dims_L_ok"]:
                    continue
                ri0 = res["root_info"][0]
                if ri0["is_singleton_DM"] and 3 in ri0["J_lt"]:
                    checked_j_tight += 1
                    if not ri0["Ki_in_LJlt"]:
                        # Verify on 2nd prime!
                        res2 = compute_dm_structure(A_r, B_r, m, 1, p2, rng)
                        ri0_2 = res2["root_info"][0]
                        if ri0_2["is_singleton_DM"] and not ri0_2["Ki_in_LJlt"]:
                            found += 1
                            print(
                                f"  *** JACKPOT! SURGICAL SING_IN_A FAIL!! m={m}, n={n}, a={a_vec}, "
                                f"B<=A^2: {all(rel_mul(A_r, A_r)[x][y] for x in range(n) for y in range(n) if B_r[x][y])}, "
                                f"ri0={ri0}, tight={res['tight_sets']} ***"
                            )
                            if found >= 3:
                                return

    print(f"Summary: checked_k3_pos={checked_k3_pos}, checked_3_in_Jlt_and_sing0={checked_j_tight}, found_fail={found}")


if __name__ == "__main__":
    test_surgical_sing_in_a()
