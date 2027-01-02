#!/usr/bin/env python3
r"""W4-M1B-BLUE Probe 2 (Fast 5-Second Mathematical Microscope):
  H1: Stress-test P_univ^{asym}(A, w) cap P_univ^{asym}(A', w) != empty under digon-symmetrization!
  H2: Inspect self-dual fixed points p* in P_univ^{asym}(A, p*) (Transpose-Weight Duality!).
  H3: Test one-sided C1 = (A*B0)\A vs two-sided C_asym = (A*B0 cup B0*A)\A on general reflexive digraphs!
  H4: Test Semicomplete Bipartite + Cross Digons (B3): does 2-vertex support {u in L, v in R} ALWAYS work?
      And what about B2 (general bipartite) & B3 with median-order feed vertices (u_L, v_R)?
  H5: Inspect minimal n=4 failures of P(A) <= P(A') and P(A') <= P(A) from Probe 1.
"""

from __future__ import annotations

import json
import os
import random
import time

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

from w4_m1b_blue_probe1 import (
    CE5_A, Q6_A, Q6_DELBOTH_A, CE7_A, G6_BIP_A, G8_MARC_A, H2_A, OBS6_OP_A,
    build_asym_struct, is_asym_strongly_connected, transpose_A,
    solve_primal_lp, solve_dual_asym_dom, check_polytope_intersection,
    rand_reflexive, rand_bipartite_digons,
)

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))


def one_sided_c1_c2(A: list[list[int]], w: list[float]):
    r"""Check min_i (w(N^+_asym(i)) - w(C_1(i))) and min_i (w(N^+_asym(i)) - w(C_2(i)))
    where C_1 = (A*B0)\A (Type-2 from E_asym) and C_2 = (B0*A)\A (Type-1 from E_asym)."""
    n = len(A)
    E_asym = {(i, j) for i in range(n) for j in range(n) if i != j and A[i][j] == 1 and A[j][i] == 0}
    r1, r2, rb = [], [], []
    for i in range(n):
        pos = sum(w[j] for j in range(n) if (i, j) in E_asym)
        c1, c2, cb = 0.0, 0.0, 0.0
        for k in range(n):
            if A[i][k] == 1:
                continue
            in1 = any(A[i][a] == 1 and (a, k) in E_asym for a in range(n))
            in2 = any((i, b) in E_asym and A[b][k] == 1 for b in range(n))
            if in1:
                c1 += w[k]
            if in2:
                c2 += w[k]
            if in1 or in2:
                cb += w[k]
        r1.append(pos - c1)
        r2.append(pos - c2)
        rb.append(pos - cb)
    return min(r1), min(r2), min(rb)


def test_2vertex_bipartite(A: list[list[int]], w: list[float], nL: int):
    """Checks if there exists u in L, v in R and alpha in [0,1] such that
    p = alpha e_u + (1-alpha) e_v in P_univ^{asym}(A, w)!"""
    n = len(A)
    # Check single vertices first
    for i in range(n):
        ei = [1.0 if j == i else 0.0 for j in range(n)]
        val, _, _ = solve_primal_lp(A, w, "asym_dom", fixed_p=ei)
        if val <= 1e-8:
            return True, (i, i), ei
    # Check pairs (u, v) with u in L, v in R via dual LP restricted to support {u, v}
    st = build_asym_struct(A)
    E_asym, E_sym, C_asym, U_asym, G_sym = (
        st["E_asym"], st["E_sym"], st["C_asym"], st["U_asym"], st["Gamma_sym"]
    )
    f_edges = []
    u_in_f = {ik: [] for ik in U_asym}
    e_in_f = {e: [] for e in E_sym}
    for ik in U_asym:
        for e in G_sym[ik]:
            idx = len(f_edges)
            f_edges.append((ik, e))
            u_in_f[ik].append(idx)
            e_in_f[e].append(idx)
    mF, mEs = len(f_edges), len(E_sym)
    off_f = n
    off_u = n + mF
    nv = n + mF + mEs
    c_i = [0.0] * n
    for (a, b) in E_asym:
        c_i[a] += w[b]
    for (i, k) in C_asym:
        c_i[i] -= w[k]
    c = np.zeros(nv)
    for i in range(n):
        c[i] = c_i[i]
    for ei in range(mEs):
        c[off_u + ei] = 1.0
    rows, cols, vals, ub = [], [], [], []
    r = 0
    for ik in U_asym:
        i, k = ik
        rows.append(r); cols.append(i); vals.append(-w[k])
        for fi in u_in_f[ik]:
            rows.append(r); cols.append(off_f + fi); vals.append(1.0)
        ub.append(0.0); r += 1
    for ei, (a, b) in enumerate(E_sym):
        rows.append(r); cols.append(a); vals.append(w[b])
        for fi in e_in_f[(a, b)]:
            rows.append(r); cols.append(off_f + fi); vals.append(-1.0)
        rows.append(r); cols.append(off_u + ei); vals.append(-1.0)
        ub.append(0.0); r += 1
    A_ub = csc_matrix((vals, (rows, cols)), shape=(r, nv))
    A_eq = csc_matrix(([1.0] * n, ([0] * n, list(range(n)))), shape=(1, nv))

    for u in range(nL):
        for v in range(nL, n):
            bounds = [(0.0, None) if i in (u, v) else (0.0, 0.0) for i in range(n)] + [(0.0, None)] * (mF + mEs)
            res = linprog(c, A_ub=A_ub, b_ub=np.array(ub), A_eq=A_eq, b_eq=np.array([1.0]), bounds=bounds, method="highs")
            if res.success and res.fun <= 1e-8:
                return True, (u, v), [float(res.x[i]) for i in range(n)]
    return False, None, None


def main():
    t0 = time.time()
    rng = random.Random(202701022)

    print("=" * 85)
    print("H1: STRESS-TEST P_univ^{asym}(A, w) cap P_univ^{asym}(A', w) != empty (DIGON-SYM)")
    print("=" * 85)
    benchmarks = [
        ("CE5_w45679", CE5_A, [4, 5, 6, 7, 9]),
        ("Q6_w234568", Q6_A, [2, 3, 4, 5, 6, 8]),
        ("Q6_delboth", Q6_DELBOTH_A, [2, 5, 3, 3, 5, 4]),
        ("CE7_w", CE7_A, [1, 2, 3, 5, 5, 7, 9]),
        ("G6_bip", G6_BIP_A, [3, 3, 3, 1, 1, 1]),
        ("G8_marc", G8_MARC_A, [13, 20, 20, 4, 1, 1, 11, 11]),
        ("H2_w", H2_A, [30, 10, 19, 20, 17, 19, 10, 2, 4]),
        ("obs6op_w14", OBS6_OP_A, [14, 9, 4, 3, 11, 4]),
    ]
    h1_total = 0
    h1_disjoint = 0
    h1_disjoint_examples = []
    h1_all_edges_disjoint = 0

    # Test benchmarks first
    for name, A, w in benchmarks:
        n = len(A)
        wf = [float(x) for x in w]
        E_asym = [(u, v) for u in range(n) for v in range(n) if u != v and A[u][v] == 1 and A[v][u] == 0]
        any_common = False
        for (u, v) in E_asym:
            Ap = [r[:] for r in A]
            Ap[v][u] = 1
            ok, _ = check_polytope_intersection(A, Ap, wf, "asym_dom")
            h1_total += 1
            if ok:
                any_common = True
            else:
                h1_disjoint += 1
                h1_disjoint_examples.append((name, n, (u, v), A, w))
        if E_asym and not any_common:
            h1_all_edges_disjoint += 1

    # Random SC graphs with skewed + exponential + extreme weights on n=5, 6, 7, 8
    for n in [5, 6, 7, 8]:
        trials = 40 if n <= 6 else 25
        for tr in range(trials):
            A = rand_reflexive(n, rng, p_asym=rng.uniform(0.2, 0.45), p_dig=rng.uniform(0.0, 0.35))
            if not is_asym_strongly_connected(A):
                continue
            wmode = tr % 4
            if wmode == 0:
                w = [rng.randint(1, 20) for _ in range(n)]
            elif wmode == 1:
                w = [2 ** rng.randint(0, 6) for _ in range(n)]
            elif wmode == 2:
                w = [1] * n
                w[rng.randrange(n)] = 50
            else:
                w = [1, 1, 1, 1, 100][:n] if n <= 5 else [1] * (n - 2) + [30, 100]
                rng.shuffle(w)
            wf = [float(x) for x in w]
            E_asym = [(u, v) for u in range(n) for v in range(n) if u != v and A[u][v] == 1 and A[v][u] == 0]
            any_common = False
            for (u, v) in E_asym:
                Ap = [r[:] for r in A]
                Ap[v][u] = 1
                ok, _ = check_polytope_intersection(A, Ap, wf, "asym_dom")
                h1_total += 1
                if ok:
                    any_common = True
                else:
                    h1_disjoint += 1
                    if len(h1_disjoint_examples) < 5:
                        h1_disjoint_examples.append((f"rand_n{n}_tr{tr}", n, (u, v), A, w))
            if E_asym and not any_common:
                h1_all_edges_disjoint += 1

    print(f"  Total digon-symmetrization edges tested: {h1_total}")
    print(f"  Edges with P(A) cap P(A') == empty:      {h1_disjoint}")
    print(f"  Graphs where ALL edges have disjoint P:  {h1_all_edges_disjoint}")
    if h1_disjoint_examples:
        ex = h1_disjoint_examples[0]
        print(f"  FIRST DISJOINT EXAMPLE: {ex[0]} n={ex[1]} edge={ex[2]} w={ex[4]}")
        print(f"    A = {ex[3]}")

    print("\n" + "=" * 85)
    print("H3: ONE-SIDED C1 = (A*B0)\\A & C2 = (B0*A)\\A vs TWO-SIDED C_asym ON GENERAL REFLEXIVE")
    print("=" * 85)
    c1_fails, c2_fails, cb_fails = 0, 0, 0
    c1_ex = None
    for n in [4, 5, 6, 7, 8]:
        for tr in range(120):
            A = rand_reflexive(n, rng, p_asym=rng.uniform(0.15, 0.45), p_dig=rng.uniform(0.05, 0.45))
            w = [float(rng.choice([1, 2, 3, 5, 10, 30, 100])) for _ in range(n)]
            m1, m2, mb = one_sided_c1_c2(A, w)
            if m1 > 1e-8:
                c1_fails += 1
                if c1_ex is None or n < c1_ex[0]:
                    c1_ex = (n, A, [int(x) for x in w], m1, m2, mb)
            if m2 > 1e-8:
                c2_fails += 1
            if mb > 1e-8:
                cb_fails += 1
    print(f"  600 random reflexive+digons trials (n=4..8): C1_fails={c1_fails}, C2_fails={c2_fails}, C_asym_fails={cb_fails}")
    if c1_ex:
        print(f"  Minimal C1 fail: n={c1_ex[0]} w={c1_ex[2]} m1={c1_ex[3]} m2={c1_ex[4]} mb={c1_ex[5]}")
        print(f"    A = {c1_ex[1]}")

    print("\n" + "=" * 85)
    print("H4: SEMICOMPLETE BIPARTITE + CROSS DIGONS (B3) & GENERAL BIPARTITE (B2): 2-VERTEX SUPPORT?")
    print("=" * 85)
    # Test G6_bip first!
    ok_g6, pair_g6, p_g6 = test_2vertex_bipartite(G6_BIP_A, [3.0, 3.0, 3.0, 1.0, 1.0, 1.0], 3)
    print(f"  G6_bip (w=[3,3,3,1,1,1]): 2-vertex {{u in L, v in R}} works? {ok_g6}, pair={pair_g6}, p={[round(x,4) for x in p_g6] if p_g6 else None}")

    for label, allow_int, semi_cross in [
        ("B3_semicomp_bip_cross_digons", False, True),
        ("B2_gen_bip_cross_digons", False, False),
        ("B1_asym_bip_all_digons", True, False),
    ]:
        tot, fail_2v, fail_t1 = 0, 0, 0
        ce_2v = None
        for nL, nR in [(3, 3), (3, 4), (4, 4)]:
            for tr in range(20):
                A = rand_bipartite_digons(nL, nR, rng, allow_internal_digons=allow_int, semicomplete_cross=semi_cross)
                n = nL + nR
                if tr % 2 == 0:
                    w = [float(rng.choice([1, 2, 3, 5, 10, 30])) for _ in range(n)]
                else:
                    # G6_bip-like adversarial weights: heavy L, light R!
                    w = [float(rng.randint(8, 15)) for _ in range(nL)] + [float(rng.randint(1, 3)) for _ in range(nR)]
                ok2, pair2, _ = test_2vertex_bipartite(A, w, nL)
                tot += 1
                if not ok2:
                    fail_2v += 1
                    if ce_2v is None:
                        ce_2v = (nL, nR, A, [int(x) for x in w])
                elif pair2[0] != pair2[1]:
                    fail_t1 += 1
        print(f"  {label:30s} ({tot} trials): 2v_fails={fail_2v}, needed_2v_not_1v={fail_t1}")
        if ce_2v:
            print(f"    2v fail example: nL={ce_2v[0]}, nR={ce_2v[1]}, w={ce_2v[3]}")

    print("\n" + "=" * 85)
    print("H5: INSPECT MINIMAL n=4 FAILURES OF P(A) <= P(A') AND P(A') <= P(A)")
    print("=" * 85)
    p1 = json.load(open(os.path.join(SCRIPT_DIR, "w4_m1b_blue_probe1_results.json")))
    for key in ["min_ce_A_in_Ap", "min_ce_Ap_in_A"]:
        d = p1["digon_symmetrization"][key]
        print(f"  {key}: label={d['label']} n={d['n']} edge={d['edge']} w={d['w']} viol={d['viol']:.4f}")
        print(f"    A = {d['A']}")
        print(f"    p = {[round(x, 4) for x in d['p']]}")

    print(f"\nDone in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
