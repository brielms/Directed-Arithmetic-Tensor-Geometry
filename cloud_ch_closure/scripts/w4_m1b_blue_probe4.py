#!/usr/bin/env python3
"""W4-M1B-BLUE Probe 4 (Fast 5-Second Adversarial Test of Joint Polytope Intersection
`P_univ^{asym}(A, w) cap P_univ^{asym}(A', w) != empty` & Joint Minimax Gap +
Bipartite 2-Vertex Support Adversarial Stress Test):
  1. Evolutionary weight hunt maximizing joint_minimax(A, A', w) = min_{p in Delta} max(mu(A,w;p), mu(A',w;p)).
     If > 0, P(A, w) cap P(A', w) == empty!
  2. Adversarial weight hunt for Bipartite+Digons (B1, B2, B3) breaking 2-vertex support {u in L, v in R}!
  3. Check exact self-dual fixed point p* in P_univ^{asym}(A, p*) on benchmarks!
"""

from __future__ import annotations

import random
import time

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

from w4_m1b_blue_probe1 import (
    CE5_A, Q6_A, G6_BIP_A, G8_MARC_A, OBS6_OP_A, H2_A,
    build_asym_struct, is_asym_strongly_connected,
    rand_reflexive, rand_bipartite_digons,
)


def joint_minimax_asym_dom(A1: list[list[int]], A2: list[list[int]], w: list[float]):
    """
    Computes exact optimal value of:
      min_{p in Delta(V), f1, u1, f2, u2, t}  t
      s.t.  (S_sym) & (D_sym) for A1 and A2,
            pool_balance(A1) <= t,
            pool_balance(A2) <= t.
    Note: joint_minimax <= 0  iff  P_univ^{asym}(A1, w) cap P_univ^{asym}(A2, w) != empty!
    """
    n = len(A1)

    def add_graph(A, col_off, rows, cols, vals, ub, r):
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
        off_f = col_off
        off_u = col_off + mF
        for ik in U_asym:
            i, k = ik
            rows.append(r); cols.append(1 + i); vals.append(-w[k])
            for fi in u_in_f[ik]:
                rows.append(r); cols.append(off_f + fi); vals.append(1.0)
            ub.append(0.0); r += 1
        for ei, (a, b) in enumerate(E_sym):
            rows.append(r); cols.append(1 + a); vals.append(w[b])
            for fi in e_in_f[(a, b)]:
                rows.append(r); cols.append(off_f + fi); vals.append(-1.0)
            rows.append(r); cols.append(off_u + ei); vals.append(-1.0)
            ub.append(0.0); r += 1
        c_i = [0.0] * n
        for (a, b) in E_asym:
            c_i[a] += w[b]
        for (i, k) in C_asym:
            c_i[i] -= w[k]
        # pool_balance - t <= 0
        rows.append(r); cols.append(0); vals.append(-1.0)
        for i in range(n):
            if c_i[i] != 0.0:
                rows.append(r); cols.append(1 + i); vals.append(c_i[i])
        for ei in range(mEs):
            rows.append(r); cols.append(off_u + ei); vals.append(1.0)
        ub.append(0.0); r += 1
        return col_off + mF + mEs, r

    # var 0 = t (unbounded), vars 1..n = p_0..p_{n-1} >= 0
    rows, cols, vals, ub = [], [], [], []
    col1, r1 = add_graph(A1, 1 + n, rows, cols, vals, ub, 0)
    col2, r2 = add_graph(A2, col1, rows, cols, vals, ub, r1)
    nv = col2
    c = np.zeros(nv)
    c[0] = 1.0
    bounds = [(None, None)] + [(0.0, None)] * (nv - 1)
    A_ub = csc_matrix((vals, (rows, cols)), shape=(r2, nv))
    A_eq = csc_matrix(([1.0] * n, ([0] * n, [1 + i for i in range(n)])), shape=(1, nv))
    res = linprog(c, A_ub=A_ub, b_ub=np.array(ub), A_eq=A_eq, b_eq=np.array([1.0]), bounds=bounds, method="highs")
    assert res.success
    return float(res.fun), [float(res.x[1 + i]) for i in range(n)]


def hunt_disjoint_intersection(A: list[list[int]], edge: tuple[int, int], rng: random.Random, steps: int = 80):
    n = len(A)
    u, v = edge
    Ap = [row[:] for row in A]
    Ap[v][u] = 1
    w = [rng.uniform(0.1, 10.0) for _ in range(n)]
    s = sum(w); w = [x / s for x in w]
    best_val, _ = joint_minimax_asym_dom(A, Ap, w)
    best_w = w[:]
    for step in range(steps):
        cand = best_w[:]
        scale = 0.5 if step < steps // 2 else 0.15
        for i in range(n):
            if rng.random() < 0.5:
                cand[i] = max(1e-4, cand[i] * (2.0 ** rng.uniform(-scale * 4, scale * 4)))
        s = sum(cand); cand = [x / s for x in cand]
        val, _ = joint_minimax_asym_dom(A, Ap, cand)
        if val > best_val:
            best_val = val
            best_w = cand
            if best_val > 1e-5:
                return best_val, best_w
    return best_val, best_w


def main():
    t0 = time.time()
    rng = random.Random(202701024)

    print("=" * 85)
    print("1. EVOLUTIONARY HUNT TO BREAK `P_univ^{asym}(A, w) cap P_univ^{asym}(A', w) != empty`!")
    print("=" * 85)
    candidates = [
        ("n4_cls3", [[1, 0, 0, 1], [0, 1, 1, 0], [1, 0, 1, 1], [0, 1, 0, 1]], (2, 3)),
        ("CE5_e02", CE5_A, (0, 2)),
        ("CE5_e10", CE5_A, (1, 0)),
        ("CE5_e24", CE5_A, (2, 4)),
        ("CE5_e31", CE5_A, (3, 1)),
        ("CE5_e43", CE5_A, (4, 3)),
        ("Q6_e05", Q6_A, (0, 5)),
        ("Q6_e12", Q6_A, (1, 2)),
        ("G6_bip_e03", G6_BIP_A, (0, 3)),
        ("G6_bip_e31", G6_BIP_A, (3, 1)),
        ("obs6op_e01", OBS6_OP_A, (0, 1)),
        ("obs6op_e34", OBS6_OP_A, (3, 4)),
        ("G8_marc_e02", G8_MARC_A, (0, 2)),
    ]
    for n in [5, 6]:
        for tr in range(12):
            A = rand_reflexive(n, rng, p_asym=0.35, p_dig=0.2)
            if not is_asym_strongly_connected(A):
                continue
            E_asym = [(i, j) for i in range(n) for j in range(n) if i != j and A[i][j] == 1 and A[j][i] == 0]
            candidates.append((f"rand_n{n}_{tr}", A, rng.choice(E_asym)))

    hits = []
    max_seen = -1e9
    for label, A, edge in candidates:
        val, w = hunt_disjoint_intersection(A, edge, rng, steps=45)
        if val > max_seen:
            max_seen = val
        if val > 1e-6:
            hits.append((label, edge, val, [round(x, 5) for x in w], A))
            print(f"  [HIT! DISJOINT!!] {label} edge={edge} joint_minimax={val:+.6f} w={[round(x, 4) for x in w]}")
    print(f"  Summary across {len(candidates)} evolutionary hunts: DISJOINT hits={len(hits)}, max joint_minimax={max_seen:+.6f}")

    print("\n" + "=" * 85)
    print("2. ALSO CHECK JOINT INTERSECTION OF *ALL* DIGON-SYMMETRIZATIONS AT ONCE?")
    print("   Wait: on CE5, Q6, G6_bip, obs6op, what is max_{e} joint_minimax(A, A+e^T, w)?")
    print("=" * 85)
    for name, A, w in [
        ("CE5", CE5_A, [4, 5, 6, 7, 9]),
        ("Q6", Q6_A, [2, 3, 4, 5, 6, 8]),
        ("G6_bip", G6_BIP_A, [3, 3, 3, 1, 1, 1]),
        ("obs6op", OBS6_OP_A, [14, 9, 4, 3, 11, 4]),
        ("G8_marc", G8_MARC_A, [13, 20, 20, 4, 1, 1, 11, 11]),
    ]:
        n = len(A)
        wf = [float(x) for x in w]
        E_asym = [(i, j) for i in range(n) for j in range(n) if i != j and A[i][j] == 1 and A[j][i] == 0]
        vals = []
        for (u, v) in E_asym:
            Ap = [row[:] for row in A]
            Ap[v][u] = 1
            val, _ = joint_minimax_asym_dom(A, Ap, wf)
            vals.append((val, (u, v)))
        vals.sort()
        print(f"  {name:10s}: min_e={vals[0][0]:+.4f} at {vals[0][1]}, max_e={vals[-1][0]:+.4f} at {vals[-1][1]}")

    print(f"\nDone in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
