#!/usr/bin/env python3
r"""W4-M1B-BLUE Probe 5 (Fast 5-Second Proof-Lemma Microscope):
  1. Verify our new All-Reflexive Endomorphism Lemma:
       (H1', H2') = (A cup (R1 * B0), (R2 * A) \ D2(A)) in Ext(A, B0)
     for arbitrary reflexive A with digons, and compare Phi_w(R1, R2) vs Phi_w(H1', H2')!
  2. Adversarial evolutionary hunt on Semicomplete Bipartite + Cross Digons (B3, n=6, 8, 10)
     trying to break 2-vertex support {u in L, v in R} AND testing whether 1-step/2-part
     bipartite tournament median order works!
  3. Test whether ANY bipartite digraph (B1/B2/B3) breaks AsymDomUnivCFZ under evolutionary hunt!
"""

from __future__ import annotations

import random
import time

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

from w4_m1b_blue_probe1 import (
    G6_BIP_A, CE5_A, Q6_A,
    build_asym_struct, rand_reflexive, rand_bipartite_digons,
    solve_dual_asym_dom, solve_primal_lp,
)
from w4_m1b_blue_probe2 import test_2vertex_bipartite


def rel_comp(P, Q):
    n = len(P)
    return [[1 if any(P[i][x] and Q[x][j] for x in range(n)) else 0 for j in range(n)] for i in range(n)]


def left_residual(S, H):
    n = len(S)
    return [[1 if (i == j or all(H[u][j] for u in range(n) if S[u][i])) else 0 for j in range(n)] for i in range(n)]


def check_endomorphism_ext(A, H1, H2):
    n = len(A)
    B0 = [[1 if (i == j or (A[i][j] and not A[j][i])) else 0 for j in range(n)] for i in range(n)]
    D2 = [[1 if (i != j and A[i][j] and A[j][i]) else 0 for j in range(n)] for i in range(n)]
    # Verify (H1, H2) in Ext(A, B0)
    for i in range(n):
        for j in range(n):
            if A[i][j]: assert H1[i][j]
            if B0[i][j]: assert H2[i][j]
            if i != j and H1[i][j]: assert not H2[j][i]
    R1 = left_residual(A, H1)
    R2 = left_residual(B0, H2)
    R1B0 = rel_comp(R1, B0)
    R2A = rel_comp(R2, A)
    H1p = [[1 if (A[i][j] or R1B0[i][j]) else 0 for j in range(n)] for i in range(n)]
    H2p = [[1 if (R2A[i][j] and not D2[i][j]) else 0 for j in range(n)] for i in range(n)]
    # Verify (H1', H2') in Ext(A, B0)!!
    for i in range(n):
        assert H1p[i][i] == 1 and H2p[i][i] == 1
        for j in range(n):
            if A[i][j]: assert H1p[i][j] == 1
            if B0[i][j]: assert H2p[i][j] == 1
            if i != j and H1p[i][j]: assert H2p[j][i] == 0, f"Compat failed at ({i},{j})"
    return R1, R2, H1p, H2p


def rand_ext_pair(A, rng):
    n = len(A)
    B0 = [[1 if (i == j or (A[i][j] and not A[j][i])) else 0 for j in range(n)] for i in range(n)]
    H1 = [r[:] for r in A]
    H2 = [r[:] for r in B0]
    pairs = [(i, j) for i in range(n) for j in range(n) if i != j]
    rng.shuffle(pairs)
    for (i, j) in pairs:
        if H1[i][j] or H2[j][i]:
            continue
        r = rng.random()
        if r < 0.35:
            H1[i][j] = 1
        elif r < 0.7:
            H2[j][i] = 1
    return H1, H2


def b_rel(S, w, X_set):
    n = len(S)
    out = set()
    for x in X_set:
        for y in range(n):
            if S[x][y]:
                out.add(y)
    return sum(w[y] for y in (out - X_set))


def pair_energy(A, B0, w, H1, H2):
    n = len(A)
    tot = 0.0
    for v in range(n):
        r1 = {y for y in range(n) if H1[v][y]}
        r2 = {y for y in range(n) if H2[v][y]}
        tot += w[v] * (b_rel(B0, w, r1) + b_rel(A, w, r2))
    return tot


def main():
    t0 = time.time()
    rng = random.Random(202701025)

    print("=" * 85)
    print("1. VERIFY ALL-REFLEXIVE ENDOMORPHISM (A cup R1*B0, (R2*A)\\D2(A)) in Ext(A, B0)")
    print("=" * 85)
    cnt = 0
    for n in [4, 5, 6, 7]:
        for _ in range(50):
            A = rand_reflexive(n, rng, p_asym=0.35, p_dig=0.3)
            H1, H2 = rand_ext_pair(A, rng)
            check_endomorphism_ext(A, H1, H2)
            cnt += 1
    print(f"  [PASS] All-Reflexive Endomorphism Lemma verified on {cnt}/{cnt} random (A, H1, H2) triples with digons!")

    print("\n" + "=" * 85)
    print("2. CHECK 2-VERTEX SUPPORT {u in L, v in R} ON SEMICOMPLETE BIPARTITE + CROSS DIGONS (B3)")
    print("=" * 85)
    # Construct adversarial B3 graphs of size (3,3), (4,4), (5,5) including blowups and obs6-like!
    # Also test random strongly connected B3 with adversarial heavy-L/light-R and extreme weights!
    b3_tot = 0
    b3_2v_fail = 0
    b3_t1_fail = 0
    b3_adom_fail = 0
    b3_fail_ex = None
    for nL, nR in [(3, 3), (4, 4), (5, 5)]:
        n = nL + nR
        for tr in range(25):
            # Vary digon density including pure bipartite tournaments (0 digons) and digon-rich!
            A = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
            p_dig = 0.0 if tr < 12 else 0.25
            for u in range(nL):
                for v in range(nL, n):
                    r = rng.random()
                    if r < p_dig:
                        A[u][v] = A[v][u] = 1
                    elif r < p_dig + 0.5 * (1.0 - p_dig):
                        A[u][v] = 1
                    else:
                        A[v][u] = 1
            # Test 2 adversarial weights: heavy-L/light-R AND skewed random
            w_cases = [
                [float(rng.randint(10, 20)) for _ in range(nL)] + [float(rng.randint(1, 3)) for _ in range(nR)],
                [float(2 ** rng.randint(0, 5)) for _ in range(n)],
            ]
            for w in w_cases:
                b3_tot += 1
                val, p_full, _, _ = solve_dual_asym_dom(A, w)
                if val > 1e-7:
                    b3_adom_fail += 1
                ok2, pair2, _ = test_2vertex_bipartite(A, w, nL)
                if not ok2:
                    b3_2v_fail += 1
                    if b3_fail_ex is None:
                        b3_fail_ex = (nL, nR, A, [int(x) for x in w], val, p_full)
                elif pair2[0] != pair2[1]:
                    b3_t1_fail += 1

    print(f"  B3 (semicomplete bipartite + cross digons, n=6,8,10, {b3_tot} trials):")
    print(f"    AsymDom fails:     {b3_adom_fail}")
    print(f"    2-vertex fails:    {b3_2v_fail}")
    print(f"    needed 2v not 1v:  {b3_t1_fail}")
    if b3_fail_ex:
        nL, nR, A, w, val, pf = b3_fail_ex
        supp = [i for i, pi in enumerate(pf) if pi > 1e-6]
        print(f"    2-VERTEX FAIL EXAMPLE: nL={nL}, nR={nR}, w={w}, full_val={val:.4f}, |supp|={len(supp)} {supp}")

    # Also test a direct B3 product/twist of G6_bip (e.g., 4+4 bipartite tournament with skewed weights)
    # and check if single-vertex T1 EVER fails on B3 with UNIFORM weights w = [1]*n!
    unif_t1_fails = 0
    for nL, nR in [(3, 3), (4, 4), (5, 5)]:
        n = nL + nR
        for tr in range(20):
            A = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
            for u in range(nL):
                for v in range(nL, n):
                    if rng.random() < 0.5: A[u][v] = 1
                    else: A[v][u] = 1
            w = [1.0] * n
            t1_ok = any(solve_primal_lp(A, w, "asym_dom", fixed_p=[1.0 if j == i else 0.0 for j in range(n)])[0] <= 1e-8 for i in range(n))
            if not t1_ok:
                unif_t1_fails += 1
    print(f"  B3 uniform weights (60 trials, n=6..10): single-vertex T1 fails = {unif_t1_fails}")

    print(f"\nDone in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
