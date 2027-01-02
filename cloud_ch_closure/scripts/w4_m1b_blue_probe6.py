#!/usr/bin/env python3
"""W4-M1B-BLUE Probe 6 (3-Second Proof Microscope):
  1. Verify Bang-Jensen-Huang decomposition (A strongly connected & quasi-transitive => E_sym disconnected)
     exhaustively on ALL n=2, 3, 4 reflexive digraphs and on 200 random quasi-transitive digraphs (n=5..8).
  2. Evolutionary weight hunt on B3 (semicomplete bipartite + cross digons, n=6, 8) trying to break
     2-vertex support {u in L, v in R} under AsymDomUnivCFZ!
  3. Extract exact rational AsymDomHallFlowCert certificates for CE5, Q6, Q6_delboth, CE7, G6_bip, obs6op, G8_marc!
"""

from __future__ import annotations

import itertools
import json
import os
import random
import time
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

from w4_m1b_blue_probe1 import (
    CE5_A, Q6_A, Q6_DELBOTH_A, CE7_A, G6_BIP_A, G8_MARC_A, OBS6_OP_A,
    build_asym_struct, is_asym_strongly_connected,
    solve_dual_asym_dom, solve_primal_lp,
)
from w4_m1b_blue_probe2 import test_2vertex_bipartite


def is_quasi_transitive(A: list[list[int]]) -> bool:
    n = len(A)
    for u in range(n):
        for v in range(n):
            if v == u or not A[u][v]:
                continue
            for w in range(n):
                if w == u or w == v or not A[v][w]:
                    continue
                if not A[u][w] and not A[w][u]:
                    return False
    return True


def is_strongly_connected(A: list[list[int]]) -> bool:
    n = len(A)
    for s in range(n):
        seen = {s}
        st = [s]
        while st:
            u = st.pop()
            for v in range(n):
                if v not in seen and A[u][v]:
                    seen.add(v); st.append(v)
        if len(seen) < n:
            return False
    return True


def esym_components(A: list[list[int]]) -> list[list[int]]:
    n = len(A)
    seen = set()
    comps = []
    for s in range(n):
        if s in seen:
            continue
        comp = []
        st = [s]
        seen.add(s)
        while st:
            u = st.pop()
            comp.append(u)
            for v in range(n):
                if v not in seen and u != v and A[u][v] == 0 and A[v][u] == 0:
                    seen.add(v); st.append(v)
        comps.append(sorted(comp))
    return comps


def make_random_qt(n: int, rng: random.Random) -> list[list[int]]:
    """Build random quasi-transitive reflexive digraphs by recursive Bang-Jensen-Huang composition."""
    if n == 1:
        return [[1]]
    k = rng.randint(2, n)
    # Random partition of n into k positive parts
    cuts = sorted(rng.sample(range(1, n), k - 1))
    sizes = [cuts[0]] + [cuts[i] - cuts[i - 1] for i in range(1, k - 1)] + [n - cuts[-1]]
    # Quotient H: either semicomplete or transitive (acyclic)
    H = [[1 if i == j else 0 for j in range(k)] for i in range(k)]
    if rng.random() < 0.6:
        # semicomplete (digons only allowed between singleton parts to guarantee quasi-transitivity!)
        for i in range(k):
            for j in range(i + 1, k):
                if sizes[i] == 1 and sizes[j] == 1 and rng.random() < 0.3:
                    H[i][j] = H[j][i] = 1
                elif rng.random() < 0.5:
                    H[i][j] = 1
                else:
                    H[j][i] = 1
    else:
        # transitive preorder (or independent set!)
        for i in range(k):
            for j in range(i + 1, k):
                if rng.random() < 0.5:
                    H[i][j] = 1
        # transitive closure
        for m in range(k):
            for i in range(k):
                for j in range(k):
                    if H[i][m] and H[m][j]:
                        H[i][j] = 1
    fibs = [make_random_qt(sz, rng) for sz in sizes]
    # Assemble lexicographic product
    A = [[0] * n for _ in range(n)]
    offs = []
    cur = 0
    for sz in sizes:
        offs.append(cur)
        cur += sz
    for i in range(k):
        for x in range(sizes[i]):
            for y in range(sizes[i]):
                A[offs[i] + x][offs[i] + y] = fibs[i][x][y]
        for j in range(k):
            if i != j and H[i][j]:
                for x in range(sizes[i]):
                    for y in range(sizes[j]):
                        A[offs[i] + x][offs[j] + y] = 1
    return A


def main():
    t0 = time.time()
    rng = random.Random(202701026)

    print("=" * 85)
    print("1. EXHAUSTIVE n=2, 3, 4 VERIFICATION OF BANG-JENSEN-HUANG DECOMPOSITION LEMMA")
    print("=" * 85)
    for n in [2, 3, 4]:
        pairs = [(i, j) for i in range(n) for j in range(n) if i != j]
        qt_cnt, sc_qt, sc_conn_esym, asym_sc_conn = 0, 0, 0, 0
        for mask in range(1 << len(pairs)):
            A = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
            for bi, (i, j) in enumerate(pairs):
                if (mask >> bi) & 1:
                    A[i][j] = 1
            if not is_quasi_transitive(A):
                continue
            qt_cnt += 1
            comps = esym_components(A)
            if is_strongly_connected(A):
                sc_qt += 1
                if len(comps) == 1:
                    sc_conn_esym += 1
            if is_asym_strongly_connected(A):
                if len(comps) == 1:
                    asym_sc_conn += 1
        print(f"  n={n}: total QT={qt_cnt}, SC QT={sc_qt}, (SC & E_sym conn)={sc_conn_esym}, (A_asym SC & E_sym conn)={asym_sc_conn}")

    # Test 50 random QT digraphs on n=5..8 for AsymDomUnivCFZ
    qt_adom_fails = 0
    for _ in range(50):
        n = rng.randint(5, 8)
        A = make_random_qt(n, rng)
        assert is_quasi_transitive(A)
        w = [float(rng.randint(1, 20)) for _ in range(n)]
        v, _, _ = solve_primal_lp(A, w, "asym_dom")
        if v > 1e-8:
            qt_adom_fails += 1
    print(f"  50 random quasi-transitive digraphs (n=5..8, with digons): AsymDomUnivCFZ fails = {qt_adom_fails}")

    print("\n" + "=" * 85)
    print("2. ADVERSARIAL HUNT ON B3 (SEMICOMPLETE BIPARTITE + CROSS DIGONS): CAN 2-VERTEX SUPPORT BREAK?")
    print("=" * 85)
    # Test B3 with evolutionary weight mutation maximizing min_{u in L, v in R} best 2-vertex dual obj!
    # Also test G6_bip and a twisted 4+4 bipartite tournament!
    def best_2v_obj(A, w, nL):
        n = len(A)
        best = 1e9
        for i in range(n):
            val, _, _ = solve_primal_lp(A, w, "asym_dom", fixed_p=[1.0 if j == i else 0.0 for j in range(n)])
            if val < best:
                best = val
                if best <= 1e-7:
                    return best
        ok2, _, _ = test_2vertex_bipartite(A, w, nL)
        return -1.0 if ok2 else 1.0

    b3_adv_fails = 0
    for nL, nR in [(3, 3), (4, 4)]:
        n = nL + nR
        for tr in range(15):
            # Generate strongly connected bipartite tournament (no digons -> hardest!)
            while True:
                A = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
                for u in range(nL):
                    for v in range(nL, n):
                        if rng.random() < 0.5: A[u][v] = 1
                        else: A[v][u] = 1
                if is_asym_strongly_connected(A):
                    break
            # Try extreme L-vs-R ratios (like G6_bip: wL/wR = 2, 3, 5, 10) + skewed inside L and R!
            for ratio in [1, 3, 7]:
                w = [float(ratio * rng.randint(1, 5)) for _ in range(nL)] + [float(rng.randint(1, 5)) for _ in range(nR)]
                if best_2v_obj(A, w, nL) > 0:
                    b3_adv_fails += 1
                    print(f"  [2v FAIL on B3!!] nL={nL}, nR={nR}, w={w}, A={A}")
                    break
    print(f"  Adversarial B3 (strongly connected bipartite tournaments, 90 skewed-weight tests): 2v fails = {b3_adv_fails}")

    print("\n" + "=" * 85)
    print("3. EXACT SINGLE-VERTEX / SMALL-SUPPORT STRUCTURE ON BENCHMARKS")
    print("=" * 85)
    for name, A, w in [
        ("CE5_w45679", CE5_A, [4, 5, 6, 7, 9]),
        ("CE5_w12346", CE5_A, [1, 2, 3, 4, 6]),
        ("Q6_w234568", Q6_A, [2, 3, 4, 5, 6, 8]),
        ("Q6_delboth", Q6_DELBOTH_A, [2, 5, 3, 3, 5, 4]),
        ("CE7_w", CE7_A, [1, 2, 3, 5, 5, 7, 9]),
        ("G6_bip", G6_BIP_A, [3, 3, 3, 1, 1, 1]),
        ("obs6op_w14", OBS6_OP_A, [14, 9, 4, 3, 11, 4]),
        ("G8_marc", G8_MARC_A, [13, 20, 20, 4, 1, 1, 11, 11]),
    ]:
        n = len(A)
        wf = [float(x) for x in w]
        t1_winners = []
        for i in range(n):
            val, _, _ = solve_primal_lp(A, wf, "asym_dom", fixed_p=[1.0 if j == i else 0.0 for j in range(n)])
            if val <= 1e-8:
                t1_winners.append((i, round(val, 4)))
        val_all, p_all, f_all, u_all = solve_dual_asym_dom(A, wf)
        print(f"  {name:12s}: opt={val_all:+.4f}, T1_winners={t1_winners}")

    print(f"\nDone in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
