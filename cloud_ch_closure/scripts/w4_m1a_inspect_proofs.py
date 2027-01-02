#!/usr/bin/env python3
"""5-second mathematical proof microscope for pure tournaments:
  1. Inspect exact `factT2` solutions (p, h, f_1) on obs6^op (w=[14,9,4,3,11,4]), T11_reg (w=[7,1^10]),
     and G11 = obs6^op[obs6, 1^5] — check support, sparsity, cycle structure of h(i, a)!
  2. Test whether uniform p = (1/n)*1 ALWAYS certifies UNWEIGHTED regular tournaments (T11_reg,
     random regular n=11, 13, 15, and adversarial non-VT regular n=11)!
  3. Test simple vertex-selection rules for m = 1 (single B subset E(T) at w = 1) across ALL n=6, 7
     tournaments and obs6^op (weighted)!
  4. Test simple `h(i, a)` ansatzes (e.g. h(i, a) proportional to p_i p_a, or h(i, a) <= p_i / deg,
     or symmetric/circulation h) on obs6^op and G11!
  5. Test minimal unweighted tournament breaking T1_only(unw) via min sum(w) on obs6^op!
"""

from __future__ import annotations

import itertools
import math
import random
import time

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

from w4_m1a_tourn_census import (
    build_obs6,
    build_T11_reg,
    check_single_vertex_T1,
    lex_blowup,
    solve_tourn_univ,
    trans_tourn,
)


def solve_factT2_inspect(A: np.ndarray, w: np.ndarray, name: str):
    """Solve `factT2` and print exact (p, h) structure."""
    n = A.shape[0]
    arcs = [(a, b) for a in range(n) for b in range(n) if a != b and A[a, b] == 1]
    arc_idx = {e: idx for idx, e in enumerate(arcs)}
    non_arcs = [(i, k) for i in range(n) for k in range(n) if i != k and A[i, k] == 0]
    m_E = len(arcs)
    m_N = len(non_arcs)
    t1_edges = []
    for nk_i, (i, k) in enumerate(non_arcs):
        for b in range(n):
            if b != i and b != k and A[i, b] == 1 and A[b, k] == 1:
                t1_edges.append((nk_i, arc_idx[(i, b)]))
    m_F = len(t1_edges)
    off_p, off_f, off_h = 0, n, n + m_F
    nv = n + m_F + m_E

    ub_r, ub_c, ub_v = [], [], []
    row = 0
    nk_to_f = [[] for _ in range(m_N)]
    e_to_f = [[] for _ in range(m_E)]
    for fi, (nk_i, ei) in enumerate(t1_edges):
        nk_to_f[nk_i].append(fi)
        e_to_f[ei].append(fi)
    for nk_i, (i, k) in enumerate(non_arcs):
        wk = float(w[k])
        ub_r.append(row); ub_c.append(off_p + i); ub_v.append(-wk)
        for fi in nk_to_f[nk_i]:
            ub_r.append(row); ub_c.append(off_f + fi); ub_v.append(1.0)
        for a in range(n):
            if a != i and a != k and A[i, a] == 1 and A[a, k] == 1:
                ub_r.append(row); ub_c.append(off_h + arc_idx[(i, a)]); ub_v.append(wk)
        row += 1
    for ei, (a, b) in enumerate(arcs):
        wb = float(w[b])
        ub_r.append(row); ub_c.append(off_p + a); ub_v.append(wb)
        for fi in e_to_f[ei]:
            ub_r.append(row); ub_c.append(off_f + fi); ub_v.append(-1.0)
        for i in range(n):
            if i != a and i != b and A[i, a] == 1 and A[b, i] == 1:
                ub_r.append(row); ub_c.append(off_h + arc_idx[(i, a)]); ub_v.append(-wb)
        row += 1

    A_ub = csc_matrix((ub_v, (ub_r, ub_c)), shape=(row, nv))
    b_ub = np.zeros(row)
    A_eq = csc_matrix((np.ones(n), (np.zeros(n, dtype=int), np.arange(n))), shape=(1, nv))
    b_eq = np.array([1.0])
    bounds = [(0.0, 1.0)] * n + [(0.0, None)] * (m_F + m_E)
    # Minimize total sum of h (sparsest Type-2 flow!)
    c = np.zeros(nv)
    c[off_h : off_h + m_E] = 1.0
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
    assert res.success, f"factT2 infeasible on {name}!"
    p = res.x[:n]
    h = res.x[off_h : off_h + m_E]
    nz_p = [(i, round(float(p[i]), 5)) for i in range(n) if p[i] > 1e-7]
    nz_h = [(arcs[idx], round(float(h[idx]), 5)) for idx in range(m_E) if h[idx] > 1e-7]
    print(f"\n  [{name}] min-L1(h) factT2 solution (sum h = {float(np.sum(h)):.5f}):")
    print(f"    supp(p) = {nz_p}")
    print(f"    supp(h) = {nz_h}")
    # Also check: is h(i, a) > 0 ONLY on pairs where BOTH p[i] > 0 AND p[a] > 0?!
    only_supp = all(p[i] > 1e-7 and p[a] > 1e-7 for (i, a), _ in nz_h)
    print(f"    h supported strictly inside supp(p) x supp(p)? {only_supp}")
    # Check out-flow and in-flow of h at each vertex vs p_i
    for i, pi in nz_p:
        hout = sum(val for (u, v), val in nz_h if u == i)
        hin = sum(val for (u, v), val in nz_h if v == i)
        print(f"      v={i}: p={pi:.5f}, h_out={hout:.5f}, h_in={hin:.5f}, h_out/p={hout/pi:.4f}, h_in/p={hin/pi:.4f}")

    # ALSO test: can we force h(i, a) to be ONLY on a single directed cycle, or satisfy h_out(i) <= p_i?
    # Check min L_inf of h(i, a) / p_i! Actually check if factT2 with h_out(i) <= p_i is feasible!
    ub_r2, ub_c2, ub_v2 = list(ub_r), list(ub_c), list(ub_v)
    row2 = row
    for i in range(n):
        ub_r2.append(row2); ub_c2.append(off_p + i); ub_v2.append(-1.0)
        for a in range(n):
            if a != i and A[i, a] == 1:
                ub_r2.append(row2); ub_c2.append(off_h + arc_idx[(i, a)]); ub_v2.append(1.0)
        row2 += 1
    res2 = linprog(c, A_ub=csc_matrix((ub_v2, (ub_r2, ub_c2)), shape=(row2, nv)), b_ub=np.zeros(row2),
                   A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
    print(f"    Feasible with sum_a h(i,a) <= p_i (sub-Markov h!)? {res2.success}")
    # Check if feasible with BOTH sum_a h(i,a) <= p_i AND sum_u h(u,i) <= p_i!
    for i in range(n):
        ub_r2.append(row2); ub_c2.append(off_p + i); ub_v2.append(-1.0)
        for u in range(n):
            if u != i and A[u, i] == 1:
                ub_r2.append(row2); ub_c2.append(off_h + arc_idx[(u, i)]); ub_v2.append(1.0)
        row2 += 1
    res3 = linprog(c, A_ub=csc_matrix((ub_v2, (ub_r2, ub_c2)), shape=(row2, nv)), b_ub=np.zeros(row2),
                   A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
    print(f"    Feasible with BOTH h_out(i) <= p_i AND h_in(i) <= p_i? {res3.success}")
    if res3.success:
        p3 = res3.x[:n]
        h3 = res3.x[off_h : off_h + m_E]
        print(f"      p3={[(i, round(float(p3[i]),4)) for i in range(n) if p3[i]>1e-6]}")
        print(f"      h3={[(arcs[idx], round(float(h3[idx]),4)) for idx in range(m_E) if h3[idx]>1e-6]}")
    # Check if feasible with h(i, a) = sum_u h(u, i) (circulation, NOT equal to p_i, just <= p_i)!
    eq_r4 = [0] * n
    eq_c4 = list(range(n))
    eq_v4 = [1.0] * n
    er = 1
    for i in range(n):
        for a in range(n):
            if a != i and A[i, a] == 1:
                eq_r4.append(er); eq_c4.append(off_h + arc_idx[(i, a)]); eq_v4.append(1.0)
            if a != i and A[a, i] == 1:
                eq_r4.append(er); eq_c4.append(off_h + arc_idx[(a, i)]); eq_v4.append(-1.0)
        er += 1
    res4 = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=csc_matrix((eq_v4, (eq_r4, eq_c4)), shape=(er, nv)),
                   b_eq=np.array([1.0] + [0.0] * n), bounds=bounds, method="highs")
    print(f"    Feasible with EULERIAN h (h_out == h_in, WITHOUT forcing h_out == p_i!)? {res4.success}")
    if res4.success:
        p4 = res4.x[:n]
        h4 = res4.x[off_h : off_h + m_E]
        print(f"      p4={[(i, round(float(p4[i]),4)) for i in range(n) if p4[i]>1e-6]}")
        print(f"      h4={[(arcs[idx], round(float(h4[idx]),4)) for idx in range(m_E) if h4[idx]>1e-6]}")


def check_regular_unweighted_unif():
    print("\n" + "=" * 88)
    print("MICROSCOPE 2: DOES UNIFORM p = (1/n)*1 WORK ON ALL UNWEIGHTED REGULAR TOURNAMENTS?")
    print("=" * 88)
    rng = random.Random(20270451)
    T11 = build_T11_reg()
    for name, A in [("T11_reg", T11)]:
        n = A.shape[0]
        r_u = solve_tourn_univ(A, np.ones(n), fixed_p=np.ones(n) / n)
        r_u_t2 = solve_tourn_univ(A, np.ones(n), fixed_p=np.ones(n) / n, allowed_types=(2,))
        r_u_f2 = solve_tourn_univ(A, np.ones(n), fixed_p=np.ones(n) / n, factorize_type2=True)
        print(f"  {name:12s}: unif full={r_u['defect']:.2e} | unif T2_only={r_u_t2['defect']:.4e} | unif factT2={r_u_f2['defect']:.2e}")
    # Also test 30 random regular tournaments on n = 11, 13, 15 (built by 3-cycle flips)
    for n in [11, 13, 15]:
        fails_full = fails_f2 = fails_t2 = 0
        for _ in range(15):
            A = np.eye(n, dtype=int)
            for i in range(n):
                for s in range(1, (n - 1) // 2 + 1):
                    A[i, (i + s) % n] = 1
            for _ in range(n * n * 4):
                i, j, k = rng.sample(range(n), 3)
                if A[i, j] and A[j, k] and A[k, i]:
                    A[i, j] = A[j, k] = A[k, i] = 0
                    A[j, i] = A[k, j] = A[i, k] = 1
            w = np.ones(n)
            p = np.ones(n) / n
            if solve_tourn_univ(A, w, fixed_p=p)["defect"] > 1e-7:
                fails_full += 1
            if solve_tourn_univ(A, w, fixed_p=p, factorize_type2=True)["defect"] > 1e-7:
                fails_f2 += 1
            if solve_tourn_univ(A, w, fixed_p=p, allowed_types=(2,))["defect"] > 1e-7:
                fails_t2 += 1
        print(f"  RandReg n={n:2d} (15 trials, w=1): unif full fails={fails_full} | unif factT2 fails={fails_f2} | unif T2_only fails={fails_t2}")


def check_m1_rules():
    print("\n" + "=" * 88)
    print("MICROSCOPE 3: SIMPLE VERTEX-SELECTION RULES FOR m = 1 (B subset E(T))!")
    print("=" * 88)
    rng = random.Random(20270452)
    obs6 = build_obs6()
    obs6_op = obs6.T.copy()
    w_op = np.array([14.0, 9.0, 4.0, 3.0, 11.0, 4.0])
    T11 = build_T11_reg()
    I1 = np.array([[1]], dtype=int)
    G11 = lex_blowup(obs6_op, [obs6, I1, I1, I1, I1, I1])
    w_g11 = np.array([14*14, 14*9, 14*4, 14*3, 14*11, 14*4, 45*9, 45*4, 45*3, 45*11, 45*4], dtype=float)

    def eval_m1_rows(A, w, B):
        n = A.shape[0]
        rows = np.zeros(n)
        for i in range(n):
            pos = sum(w[b] for b in range(n) if b != i and B[i, b] == 1)
            neg = 0.0
            for k in range(n):
                if k != i and A[k, i] == 1:
                    if any(x != i and x != k and ((B[i, x] and A[x, k]) or (A[i, x] and B[x, k])) for x in range(n)):
                        neg += w[k]
            rows[i] = pos - neg
        return rows

    # Candidate rules returning a vertex u (or set of candidate vertices):
    #   R1: argmin_i w(B^+(i))                         (minimum B-outweight)
    #   R2: argmin_i (w(B^+(i)) - w(B^-(i)))           (minimum net B-flow)
    #   R3: argmin_i w(T^+(i))                         (minimum T-outweight)
    #   R4: argmin_{i in S_sink(B)} w(T^+(i))          (min T-outweight inside a sink SCC of B!)
    #   R5: argmin_{i in S_sink(B)} w(B^+(i))          (min B-outweight inside a sink SCC of B!)
    #   R6: argmax_i w(B^-(i))                         (max B-inweight)
    #   R7: min w(B^+(i)) / w(T^-(i))                  (min ratio)
    #   R8: sink SCC of B, then median-order last vertex of T|_{S_sink(B)}!
    rules = ["R1_min_Bout", "R2_min_Bnet", "R3_min_Tout", "R4_sinkB_minTout", "R5_sinkB_minBout", "R6_max_Bin"]
    fails = {r: 0 for r in rules}
    tot = 0

    def sink_scc(B):
        n = B.shape[0]
        # Tarjan / simple reachability
        reach = np.eye(n, dtype=int)
        for i in range(n):
            vis = {i}; st = [i]
            while st:
                u = st.pop()
                for v in range(n):
                    if B[u, v] and v not in vis:
                        vis.add(v); st.append(v)
            for v in vis:
                reach[i, v] = 1
        # Find SCCs
        sccs = []
        used = set()
        for i in range(n):
            if i in used: continue
            comp = [j for j in range(n) if reach[i, j] and reach[j, i]]
            used.update(comp)
            sccs.append(comp)
        # Return a sink SCC (no B-arc leaving)
        for comp in sccs:
            cset = set(comp)
            if all(B[u, v] == 0 for u in comp for v in range(n) if v not in cset):
                return comp
        return list(range(n))

    for cname, A, w in [("obs6_unif", obs6, np.ones(6)), ("obs6op_w", obs6_op, w_op), ("T11_unif", T11, np.ones(11)), ("G11_both", G11, w_g11)]:
        n = A.shape[0]
        for tr in range(150):
            p_on = rng.choice([0.15, 0.3, 0.5, 0.7, 0.9, 1.0])
            B = np.zeros((n, n), dtype=int)
            for i in range(n):
                for j in range(n):
                    if i != j and A[i, j] and rng.random() < p_on:
                        B[i, j] = 1
            rows = eval_m1_rows(A, w, B)
            tot += 1
            bout = [sum(w[j] for j in range(n) if B[i, j]) for i in range(n)]
            binw = [sum(w[j] for j in range(n) if B[j, i]) for i in range(n)]
            tout = [sum(w[j] for j in range(n) if j != i and A[i, j]) for i in range(n)]
            sscc = sink_scc(B)
            picks = {
                "R1_min_Bout": min(range(n), key=lambda i: bout[i]),
                "R2_min_Bnet": min(range(n), key=lambda i: bout[i] - binw[i]),
                "R3_min_Tout": min(range(n), key=lambda i: tout[i]),
                "R4_sinkB_minTout": min(sscc, key=lambda i: tout[i]),
                "R5_sinkB_minBout": min(sscc, key=lambda i: bout[i]),
                "R6_max_Bin": max(range(n), key=lambda i: binw[i]),
            }
            for r, u in picks.items():
                if rows[u] > 1e-9:
                    fails[r] += 1
    for r in rules:
        print(f"  {r:20s}: fails = {fails[r]:3d} / {tot}")


def main():
    t0 = time.time()
    obs6 = build_obs6()
    obs6_op = obs6.T.copy()
    w_op = np.array([14.0, 9.0, 4.0, 3.0, 11.0, 4.0])
    T11 = build_T11_reg()
    w_t11 = np.array([7.0] + [1.0] * 10)
    I1 = np.array([[1]], dtype=int)
    G11 = lex_blowup(obs6_op, [obs6, I1, I1, I1, I1, I1])
    w_g11 = np.array([14*14, 14*9, 14*4, 14*3, 14*11, 14*4, 45*9, 45*4, 45*3, 45*11, 45*4], dtype=float)

    print("=" * 88)
    print("MICROSCOPE 1: EXACT `factT2` ANATOMY ON HARDEST TOURNAMENTS")
    print("=" * 88)
    solve_factT2_inspect(obs6_op, w_op, "obs6^op (w=[14,9,4,3,11,4])")
    solve_factT2_inspect(T11, w_t11, "T11_reg (w=[7,1^10])")
    solve_factT2_inspect(G11, w_g11, "G11 = obs6^op[obs6, 1^5] (BOTH T1 & T2 fail!)")

    check_regular_unweighted_unif()
    check_m1_rules()
    print(f"\nDone in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
