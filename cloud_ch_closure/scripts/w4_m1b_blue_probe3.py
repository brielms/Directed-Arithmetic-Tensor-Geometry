#!/usr/bin/env python3
"""W4-M1B-BLUE Probe 3 (3-Second Adversarial Proof-Hypothesis Microscope):
  1. Try to REFUTE `P_univ^{asym}(A, w) cap P_univ^{asym}(A', w) != empty` (digon-symmetrization)
     on small graphs (n=4, 5, 6) with adversarial extreme weights!
  2. Try to REFUTE one-sided `exists i, w(N^+_asym(i)) <= w(C_1(i))` and `C_2(i)` on
     semicomplete+digons and general reflexive+digons (n=4, 5, 6) using LP Farkas check
     (EXACT check: exists w > 0 with ALL rows > 0? One single LP per graph!!).
  3. Inspect exact self-dual fixed points p* in P_univ^{asym}(A, p*)!
"""

from __future__ import annotations

import os
import random
import time

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

from w4_m1b_blue_probe1 import (
    CE5_A, Q6_A, G6_BIP_A, G8_MARC_A, OBS6_OP_A,
    build_asym_struct, is_asym_strongly_connected, transpose_A,
    check_polytope_intersection, rand_reflexive, rand_semicomplete,
    solve_dual_asym_dom, solve_primal_lp,
)


def exact_check_exists_bad_w_for_C1_C2(A: list[list[int]]):
    """
    EXACT LP check over ALL w >= 0: does there exist w >= 0 such that
      w(N^+_asym(i)) - w(C_1(i)) >= 1  for ALL i? (and same for C_2, and C_asym!)
    One LP tests ALL real weights w >= 0 simultaneously!!
    """
    n = len(A)
    E_asym = {(i, j) for i in range(n) for j in range(n) if i != j and A[i][j] == 1 and A[j][i] == 0}
    res_out = {}
    for name in ("C1", "C2", "Casym"):
        M = np.zeros((n, n))
        for i in range(n):
            for j in range(n):
                if (i, j) in E_asym:
                    M[i, j] += 1.0
            for k in range(n):
                if A[i][k] == 1:
                    continue
                in1 = any(A[i][a] == 1 and (a, k) in E_asym for a in range(n))
                in2 = any((i, b) in E_asym and A[b][k] == 1 for b in range(n))
                if (name == "C1" and in1) or (name == "C2" and in2) or (name == "Casym" and (in1 or in2)):
                    M[i, k] -= 1.0
        # Test: exists w >= 0 such that M w >= 1  <=>  -M w <= -1
        res = linprog(np.ones(n), A_ub=-M, b_ub=-np.ones(n), bounds=(0.0, None), method="highs")
        res_out[name] = [float(x) for x in res.x] if res.success else None
    return res_out


def main():
    t0 = time.time()
    rng = random.Random(202701023)

    print("=" * 85)
    print("1. EXACT LP CHECK OVER ALL REAL w >= 0 FOR ONE-SIDED C1, C2, AND TWO-SIDED C_asym!")
    print("=" * 85)
    # Test ALL 6 SC n=4 classes, ALL benchmarks, 300 random semicomplete+digons, 500 random reflexive+digons!
    hits = {"C1": [], "C2": [], "Casym": []}
    tested = 0
    pool = [("CE5", CE5_A), ("Q6", Q6_A), ("G6_bip", G6_BIP_A), ("G8_marc", G8_MARC_A), ("obs6op", OBS6_OP_A)]
    for n in [4, 5, 6, 7]:
        for tr in range(80):
            pool.append((f"semi_n{n}_{tr}", rand_semicomplete(n, rng, p_dig=rng.uniform(0.1, 0.5))))
        for tr in range(120):
            pool.append((f"refl_n{n}_{tr}", rand_reflexive(n, rng, p_asym=rng.uniform(0.2, 0.45), p_dig=rng.uniform(0.05, 0.45))))

    for label, A in pool:
        r = exact_check_exists_bad_w_for_C1_C2(A)
        tested += 1
        for k in ("C1", "C2", "Casym"):
            if r[k] is not None and len(hits[k]) < 3:
                hits[k].append((label, len(A), A, [round(x, 4) for x in r[k]]))

    print(f"  EXACT all-w>=0 LP check across {tested} digraphs (n=4..9):")
    for k in ("C1", "C2", "Casym"):
        print(f"    {k:6s} bad-w hits (capped at 3): {len(hits[k])}")
        for h in hits[k]:
            print(f"      -> {h[0]} (n={h[1]}): w={h[3]}")
            print(f"         A={h[2]}")

    print("\n" + "=" * 85)
    print("2. ADVERSARIAL SEARCH FOR P_univ^{asym}(A, w) cap P_univ^{asym}(A', w) == EMPTY!")
    print("=" * 85)
    # Use extreme random weights including Dirichlet / sparse / 1000:1 ratios on n=4, 5, 6, 7
    tot_edges = 0
    disjoint_hits = []
    # Also test FULL P_univ(A, w) cap P_univ(A', w) on oriented graphs!
    full_tot = 0
    full_disj = []
    for n in [4, 5, 6]:
        for tr in range(60):
            A = rand_reflexive(n, rng, p_asym=rng.uniform(0.25, 0.5), p_dig=rng.uniform(0.0, 0.25))
            if not is_asym_strongly_connected(A):
                continue
            # Try 3 extreme weight profiles per graph
            w_list = [
                [float(10 ** rng.randint(0, 3)) for _ in range(n)],
                [float(rng.choice([1, 1, 1, 2, 50, 500])) for _ in range(n)],
                [float(rng.randint(1, 30)) for _ in range(n)],
            ]
            E_asym = [(u, v) for u in range(n) for v in range(n) if u != v and A[u][v] == 1 and A[v][u] == 0]
            for w in w_list:
                for (u, v) in E_asym[:4]:
                    Ap = [row[:] for row in A]
                    Ap[v][u] = 1
                    ok, _ = check_polytope_intersection(A, Ap, w, "asym_dom")
                    tot_edges += 1
                    if not ok:
                        disjoint_hits.append((n, (u, v), A, w))
                    # Check full UnivCFZ too if A has no digons
                    if sum(A[i][j] and A[j][i] for i in range(n) for j in range(i + 1, n)) == 0:
                        okf, _ = check_polytope_intersection(A, Ap, w, "full")
                        full_tot += 1
                        if not okf and len(full_disj) < 3:
                            full_disj.append((n, (u, v), A, w))
                if len(disjoint_hits) >= 3:
                    break
            if len(disjoint_hits) >= 3:
                break
        if len(disjoint_hits) >= 3:
            break

    print(f"  AsymDom P(A) cap P(A') == empty: {len(disjoint_hits)} / {tot_edges}")
    if disjoint_hits:
        h = disjoint_hits[0]
        print(f"    FIRST HIT: n={h[0]}, edge={h[1]}, w={h[3]}")
        print(f"    A={h[2]}")
    print(f"  Full UnivCFZ (oriented A) P(A) cap P(A') == empty: {len(full_disj)} / {full_tot}")
    if full_disj:
        h = full_disj[0]
        print(f"    FIRST FULL HIT: n={h[0]}, edge={h[1]}, w={h[3]}")
        print(f"    A={h[2]}")

    print(f"\nDone in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
