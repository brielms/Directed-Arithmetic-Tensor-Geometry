#!/usr/bin/env python3
"""W2-A-BLUE Engine 1B+: Stress-test the 1B+ (Frobenius + F01) symplectic rank symmetry
over 300 random asymmetric (A, B0 <= B1) triples, AND inspect exact commutant & algebra structure!
"""

from __future__ import annotations

import random
import time

from w2_a_blue_symplectic import (
    P_MOD,
    gf_nullspace_dim,
    gf_rank,
    gram_rank_L_and_T,
    rand_supported,
    rel_mul,
    rel_off,
    rel_union,
    trace_orth_basis,
    zero_mat,
)


def main():
    t0 = time.time()
    rng = random.Random(20270202)
    M_cross = [[0, 1], [1, 0]]

    print("=" * 88)
    print("PART 1: 300 RANDOM ASYMMETRIC (A, B0 <= B1) STRESS TEST ON 1B+ (n=4, 5)")
    print("=" * 88)
    asym_1Bp = 0
    asym_1Bp_sameF = 0
    asym_1Bp_E1zero = 0
    asym_1Bp_diag = 0

    for k in range(300):
        n = 4 if k < 200 else 5
        A = [[1 if (i == j or rng.random() < 0.35) else 0 for j in range(n)] for i in range(n)]
        B0 = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
        B1 = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
        for i in range(n):
            for j in range(n):
                if i != j and A[j][i] == 0:
                    u = rng.random()
                    if u < 0.35:
                        B0[i][j] = 1
                        B1[i][j] = 1
                    elif u < 0.75:
                        B1[i][j] = 1
        C0o = rel_off(rel_union(rel_mul(A, B0), rel_mul(B0, A)))
        C1o = rel_off(rel_union(rel_mul(A, B1), rel_mul(B1, A)))
        R0 = trace_orth_basis(C0o)
        R1 = trace_orth_basis(C1o)

        E0 = rand_supported(A, rng)
        E1 = rand_supported(A, rng)
        F0 = rand_supported(B0, rng)
        F01 = rand_supported(B0, rng)
        F1 = rand_supported(B1, rng)

        # Variant 1: 1B+ general: [(0, F01), (E0, F0)], [(E0, F0), (E1, F1)]
        rL, rT = gram_rank_L_and_T([[(zero_mat(n), F01), (E0, F0)], [(E0, F0), (E1, F1)]], [R0, R1], n, M_coup=M_cross)
        if rL != rT:
            asym_1Bp += 1
            if asym_1Bp <= 5:
                print(f"  [1B+ ASYM k={k} n={n}] L={rL} vs T={rT} (diff={rL-rT:+d}) |R0|={len(R0)} |R1|={len(R1)}")

        # Variant 2: 1B+ with F01 = F0: [(0, F0), (E0, F0)], [(E0, F0), (E1, F1)]
        rL2, rT2 = gram_rank_L_and_T([[(zero_mat(n), F0), (E0, F0)], [(E0, F0), (E1, F1)]], [R0, R1], n, M_coup=M_cross)
        if rL2 != rT2:
            asym_1Bp_sameF += 1
            if asym_1Bp_sameF <= 5:
                print(f"  [1B+(F01=F0) ASYM k={k} n={n}] L={rL2} vs T={rT2} (diff={rL2-rT2:+d})")

        # Variant 3: 1B+ with E1 = 0 (SHARED SINGLE E0!!): [(0, F01), (E0, F0)], [(E0, F0), (0, F1)]
        rL3, rT3 = gram_rank_L_and_T([[(zero_mat(n), F01), (E0, F0)], [(E0, F0), (zero_mat(n), F1)]], [R0, R1], n, M_coup=M_cross)
        if rL3 != rT3:
            asym_1Bp_E1zero += 1
            if asym_1Bp_E1zero <= 5:
                print(f"  [1B+(E1=0) ASYM k={k} n={n}] L={rL3} vs T={rT3} (diff={rL3-rT3:+d})")

        # Variant 4: 1B+ with F0 = 0 (pure off-diag F01, F1): [(0, F01), (E0, 0)], [(E0, 0), (E1, F1)]
        rL4, rT4 = gram_rank_L_and_T([[(zero_mat(n), F01), (E0, zero_mat(n))], [(E0, zero_mat(n)), (E1, F1)]], [R0, R1], n, M_coup=M_cross)
        if rL4 != rT4:
            asym_1Bp_diag += 1
            if asym_1Bp_diag <= 5:
                print(f"  [1B+(F0=0) ASYM k={k} n={n}] L={rL4} vs T={rT4} (diff={rL4-rT4:+d})")

    print(f"\nRESULTS (300 random asymmetric triples):")
    print(f"  1B+ general  [(0,F01),(E0,F0)], [(E0,F0),(E1,F1)]:  asym = {asym_1Bp}/300")
    print(f"  1B+ (F01=F0) [(0,F0), (E0,F0)], [(E0,F0),(E1,F1)]:  asym = {asym_1Bp_sameF}/300")
    print(f"  1B+ (E1=0)   [(0,F01),(E0,F0)], [(E0,F0),(0, F1)]:  asym = {asym_1Bp_E1zero}/300")
    print(f"  1B+ (F0=0)   [(0,F01),(E0,0)],  [(E0,0), (E1,F1)]:  asym = {asym_1Bp_diag}/300")

    # PART 2: Check on the EXACT 3 asymmetric triples from w2_a_blue_symplectic + test if 1B+ has Phi surjective & commutant!
    print("\n" + "=" * 88)
    print("PART 2: TEST 1B+ (E1=0) AND 1B+ GENERAL ON PHI SURJECTIVITY & COMMUTANT [P, E] = 0!")
    print("=" * 88)
    # Build C4, C5, and a HYPOTHETICAL counterexample? No, test on C4, C5, G6_bip, and synthetic counterexample patterns!
    # WAIT: Let's test if Phi_1B+(E1=0) is surjective on C4, C5 (where d0=d1=0) and what the commutant dimension is!
    for name, n, edges in [
        ("C4", 4, [(i, (i + 1) % 4) for i in range(4)]),
        ("C5", 5, [(i, (i + 1) % 5) for i in range(5)]),
    ]:
        A = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
        for u, v in edges:
            A[u][v] = 1
        B0 = [r[:] for r in A]
        B1 = rel_mul(A, A)
        C0o = rel_off(rel_union(rel_mul(A, B0), rel_mul(B0, A)))
        C1o = rel_off(rel_union(rel_mul(A, B1), rel_mul(B1, A)))
        Ao, B0o, B1o = rel_off(A), rel_off(B0), rel_off(B1)

        E0 = rand_supported(A, rng)
        E1 = rand_supported(A, rng)
        F0 = rand_supported(B0, rng)
        F01 = rand_supported(B0, rng)
        F1 = rand_supported(B1, rng)

        for label, use_E1 in [("1B+ general", True), ("1B+ (E1=0)", False)]:
            E1_use = E1 if use_E1 else zero_mat(n)
            # Check row-by-row Phi_i:
            # Slot 0: X0 F0 - Y0 E0 + X1 F01 in Z0
            # Slot 1: X0 F1 - Y0 E1_use + X1 F0 - Y1 E0 in Z1
            coranks = []
            for i in range(n):
                x0_js = [j for j in range(n) if Ao[i][j]]
                y0_js = [j for j in range(n) if B0o[i][j]]
                x1_js = [j for j in range(n) if Ao[i][j]]
                y1_js = [j for j in range(n) if B1o[i][j]]
                z0_ks = [k for k in range(n) if C0o[i][k]]
                z1_ks = [k for k in range(n) if C1o[i][k]]
                cod_dim = len(z0_ks) + len(z1_ks)
                rows = []
                for j in x0_js:
                    rows.append([F0[j][k] for k in z0_ks] + [F1[j][k] for k in z1_ks])
                for j in y0_js:
                    rows.append([(-E0[j][k]) % P_MOD for k in z0_ks] + [(-E1_use[j][k]) % P_MOD for k in z1_ks])
                for j in x1_js:
                    rows.append([F01[j][k] for k in z0_ks] + [F0[j][k] for k in z1_ks])
                for j in y1_js:
                    rows.append([0] * len(z0_ks) + [(-E0[j][k]) % P_MOD for k in z1_ks])
                coranks.append(cod_dim - gf_rank(rows, cod_dim))

            # Check commutant for P in 1B+ (E1=0 or general):
            # P^(0) = ((0, Q01), (P0, Q0)), P^(1) = ((P0, Q0), (P1, Q1))
            #Wait: in 1B+ (E1=0), we can ALSO take P1 = 0!!
            # CHECK [P^(a), E^(b)]_cross = 0 when E1 = 0 AND P1 = 0!
            # (0,0): P0 F01 - Q01 E0 = 0
            # (0,1): P0 F0 - Q0 E0 = 0  (since E1 = 0!)
            # (1,0): P0 F0 - Q0 E0 = 0  (since P1 = 0!)  <-- SAME EQUATION AS (0,1)!!
            # (1,1): P0 F1 - Q1 E0 = 0  (since E1 = 0 and P1 = 0!)
            # WAIT A SECOND!! CHECK THAT!!
            # When E1 = 0 and P1 = 0:
            #   Eq (0,0): P0 F01 = Q01 E0
            #   Eq (0,1) & (1,0): P0 F0 = Q0 E0
            #   Eq (1,1): P0 F1 = Q1 E0
            # Wait: let's check BOTH P1=0 and P1!=0!
            for p_mode in ["P in 1B+ (P1 free)", "P in 1B+ (P1=0)"]:
                p_dims = []
                for i in range(n):
                    a_js = [j for j in range(n) if A[i][j]]
                    b0_js = [j for j in range(n) if B0[i][j]]
                    b1_js = [j for j in range(n) if B1[i][j]]
                    # vars: P0 (A), Q0 (B0), Q01 (B0), [P1 (A)], Q1 (B1)
                    has_p1 = ("free" in p_mode)
                    nP0, nQ0, nQ01 = len(a_js), len(b0_js), len(b0_js)
                    nP1 = len(a_js) if has_p1 else 0
                    nQ1 = len(b1_js)
                    ncols = nP0 + nQ0 + nQ01 + nP1 + nQ1
                    eqs = []
                    # (0,0): P0 F01 - Q01 E0 = 0
                    for k in range(n):
                        eqs.append([F01[j][k] for j in a_js] + [0] * nQ0 + [(-E0[j][k]) % P_MOD for j in b0_js] + [0] * nP1 + [0] * nQ1)
                    # (0,1): P0 F0 - Q0 E0 - Q01 E1_use = 0
                    for k in range(n):
                        eqs.append([F0[j][k] for j in a_js] + [(-E0[j][k]) % P_MOD for j in b0_js] + [(-E1_use[j][k]) % P_MOD for j in b0_js] + [0] * nP1 + [0] * nQ1)
                    # (1,0): P0 F0 - Q0 E0 + P1 F01 = 0
                    for k in range(n):
                        eqs.append([F0[j][k] for j in a_js] + [(-E0[j][k]) % P_MOD for j in b0_js] + [0] * nQ01 + ([F01[j][k] for j in a_js] if has_p1 else []) + [0] * nQ1)
                    # (1,1): P0 F1 - Q0 E1_use + P1 F0 - Q1 E0 = 0
                    for k in range(n):
                        eqs.append([F1[j][k] for j in a_js] + [(-E1_use[j][k]) % P_MOD for j in b0_js] + [0] * nQ01 + ([F0[j][k] for j in a_js] if has_p1 else []) + [(-E0[j][k]) % P_MOD for j in b1_js])
                    p_dims.append(gf_nullspace_dim(eqs, ncols))
                print(f"  [{name} | {label:12s} | {p_mode:18s}] Phi coranks={coranks}, comm row dims={p_dims}")

    print(f"Done in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
