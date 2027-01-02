#!/usr/bin/env python3
"""3-second microscope testing:
  1. z-dependent Fisher skew-symmetric games:
       - F1: q_sink(M_z)       where M_z[i,j]   = w_i w_j (A[i,j] z[i,j] - A[j,i] z[j,i])
       - F2: q_sink(M_y)       where M_y[i,j]   = w_i w_j (A[i,j] y[j,i] - A[j,i] y[i,j])
       - F3: q_sink(M_{z+y})   where M_zy[i,j]  = w_i w_j (A[i,j](z[i,j]+y[j,i]) - A[j,i](z[j,i]+y[i,j]))
       - F4: q_sink(M_{z+eT})  where M[i,j]     = w_i w_j (A[i,j](z[i,j]+1e-3) - A[j,i](z[j,i]+1e-3))
       - F5: q_sink(M_{y+eT})  where M[i,j]     = w_i w_j (A[i,j](y[j,i]+1e-3) - A[j,i](y[i,j]+1e-3))
       - F6: q_sink(M_R)       where M_R[i,j]   = w_i w_j (R[i,j] - R[j,i]) (note: R[i,j]-R[j,i] = z[i,j]+y[j,i] = F3!)
     Test on obs6, obs6^op (w=[14,9,4,3,11,4]), T11_reg (w=1 & w=[7,1^10]), G11, T_9, T_10,
     PLUS adversarial hill-climbing on z to TRY TO BREAK each Fisher game!
  2. Test `Euler-factT2` (circulation h: h_out(i) == h_in(i), NOT forced == p_i!) across 200 random weighted tournaments!
"""

from __future__ import annotations

import math
import random
import time

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

from w4_m1a_tourn_census import build_obs6, build_T11_reg, lex_blowup, trans_tourn


def compute_y_and_rows(A: np.ndarray, w: np.ndarray, z: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    n = A.shape[0]
    y = np.zeros((n, n))
    rows = np.zeros(n)
    for i in range(n):
        pos = 0.0
        neg = 0.0
        for j in range(n):
            if j == i:
                continue
            if A[i, j] == 1:
                pos += w[j] * z[i, j]
            else:
                mx = 0.0
                for x in range(n):
                    if x != i and x != j and A[i, x] == 1 and A[x, j] == 1:
                        v = z[i, x] if z[i, x] >= z[x, j] else z[x, j]
                        if v > mx:
                            mx = v
                y[i, j] = mx
                neg += w[j] * mx
        rows[i] = pos - neg
    return y, rows


def solve_skew_game_sink(M: np.ndarray) -> np.ndarray:
    """Find p in Delta(V) with M p >= 0 (i.e. -M p <= 0). Since M^T = -M, always feasible!"""
    n = M.shape[0]
    # Add tiny max-entropy / uniform preference? Just LP feasibility (or analytic center? No, any equilibrium!)
    # Wait: test BOTH a vertex equilibrium AND max-support (maximizing min_i or sum of slack) if multiple exist!
    res = linprog(
        np.zeros(n),
        A_ub=-M,
        b_ub=np.zeros(n),
        A_eq=np.ones((1, n)),
        b_eq=np.array([1.0]),
        bounds=[(0.0, 1.0)] * n,
        method="highs",
    )
    if not res.success:
        return np.ones(n) / n
    return res.x


def eval_fisher_variants(A: np.ndarray, w: np.ndarray, z: np.ndarray) -> dict[str, float]:
    n = A.shape[0]
    y, rows = compute_y_and_rows(A, w, z)
    # Build skew-symmetric matrices (note: if M is scaled by w_i w_j, then p_tilde = w_i p_i => p_i prop q_i / w_i!)
    # WAIT: CHECK BOTH unweighted M (p = q) AND w-scaled M (p_i = q_i / w_i)!
    # Wait: if (M_w q)_i = sum_j w_i w_j (A_ij z_ij - A_ji z_ji) q_j >= 0,
    # dividing by w_i gives sum_j (w_j q_j) (A_ij z_ij - A_ji z_ji) >= 0, which just makes r_j = w_j q_j solve unweighted M!
    # Wait: so q_i = r_i / w_i! Let's test BOTH r (unscaled) AND r / w (w-inverse scaled)!
    Az = A * z
    AyT = A * y.T
    Mz = Az - Az.T
    My = AyT - AyT.T
    Mzy = (Az + AyT) - (Az + AyT).T
    Mz_eps = (Az + 1e-4 * (A - np.eye(n))) - (Az + 1e-4 * (A - np.eye(n))).T
    My_eps = (AyT + 1e-4 * (A - np.eye(n))) - (AyT + 1e-4 * (A - np.eye(n))).T
    Mzy_eps = (Az + AyT + 1e-4 * (A - np.eye(n))) - (Az + AyT + 1e-4 * (A - np.eye(n))).T

    out = {}
    for name, M in [("Mz", Mz), ("My", My), ("Mzy", Mzy), ("Mz_eps", Mz_eps), ("My_eps", My_eps), ("Mzy_eps", Mzy_eps)]:
        q = solve_skew_game_sink(M)
        out[name + "_raw"] = float(np.dot(q, rows))
        pw = q / np.maximum(w, 1e-12)
        pw /= pw.sum()
        out[name + "_divw"] = float(np.dot(pw, rows))
        # Also test q * w!
        pm = q * w
        if pm.sum() > 0:
            pm /= pm.sum()
            out[name + "_mulw"] = float(np.dot(pm, rows))
        else:
            out[name + "_mulw"] = float(np.dot(q, rows))
    return out


def test_fisher_games():
    print("=" * 90)
    print("PART 1: TESTING z-DEPENDENT FISHER SKEW-SYMMETRIC GAMES (RANDOM + ADVERSARIAL z!)")
    print("=" * 90)
    rng = random.Random(20270460)
    obs6 = build_obs6()
    obs6_op = obs6.T.copy()
    w_op = np.array([14.0, 9.0, 4.0, 3.0, 11.0, 4.0])
    T10 = lex_blowup(obs6, [trans_tourn(1)] * 5 + [trans_tourn(5)])
    T11 = build_T11_reg()
    w_t11 = np.array([7.0] + [1.0] * 10)
    I1 = np.array([[1]], dtype=int)
    G11 = lex_blowup(obs6_op, [obs6, I1, I1, I1, I1, I1])
    w_g11 = np.array([14*14, 14*9, 14*4, 14*3, 14*11, 14*4, 45*9, 45*4, 45*3, 45*11, 45*4], dtype=float)

    cases = [
        ("obs6_unif", obs6, np.ones(6)),
        ("obs6op_w", obs6_op, w_op),
        ("T10_unw", T10, np.ones(10)),
        ("T11_unif", T11, np.ones(11)),
        ("T11_w7", T11, w_t11),
        ("G11_both", G11, w_g11),
    ]
    for k in range(4):
        A = np.eye(7, dtype=int)
        for i in range(7):
            for j in range(i + 1, 7):
                if rng.random() < 0.5: A[i, j] = 1
                else: A[j, i] = 1
        cases.append((f"rand7_{k}", A, np.ones(7)))

    keys = None
    fails = {}
    worst = {}
    tot = 0
    for cname, A, w in cases:
        n = A.shape[0]
        for tr in range(60):
            z = np.zeros((n, n))
            mode = tr % 3
            for i in range(n):
                for j in range(n):
                    if i != j and A[i, j]:
                        if mode == 0:
                            z[i, j] = 1.0 if rng.random() < 0.5 else 0.0
                        elif mode == 1:
                            z[i, j] = rng.choice([0.0, 0.5, 1.0])
                        else:
                            z[i, j] = rng.random()
            vals = eval_fisher_variants(A, w, z)
            if keys is None:
                keys = list(vals.keys())
                fails = {k: 0 for k in keys}
                worst = {k: (-1e9, "") for k in keys}
            tot += 1
            for k, v in vals.items():
                if v > 1e-7:
                    fails[k] += 1
                if v > worst[k][0]:
                    worst[k] = (v, cname)

    for k in sorted(keys):
        print(f"  {k:16s}: fails = {fails[k]:3d}/{tot} | worst = {worst[k][0]:+.4f} ({worst[k][1]})")

    # ADVERSARIAL HILL-CLIMBING on the top survivors (especially Mzy_divw, Mzy_raw, Mz_raw, My_raw, etc.)!
    survivors = [k for k in keys if fails[k] == 0]
    print(f"\n  ZERO-FAILURE SURVIVORS ({len(survivors)}): {survivors}")
    if survivors:
        print("  --- Adversarial hill-climb on z to TRY TO BREAK each zero-failure survivor! ---")
        for sk in survivors:
            best_v = -1e9
            best_info = ""
            for cname, A, w in cases[:6]:
                n = A.shape[0]
                arcs = [(i, j) for i in range(n) for j in range(n) if i != j and A[i, j]]
                for rs in range(8):
                    z = np.zeros((n, n))
                    for (i, j) in arcs:
                        z[i, j] = rng.random()
                    cur_v = eval_fisher_variants(A, w, z)[sk]
                    for step in range(40):
                        z2 = z.copy()
                        for _ in range(rng.randint(1, 3)):
                            i, j = rng.choice(arcs)
                            z2[i, j] = min(1.0, max(0.0, z2[i, j] + rng.gauss(0, 0.3)))
                        v2 = eval_fisher_variants(A, w, z2)[sk]
                        if v2 > cur_v:
                            cur_v = v2
                            z = z2
                    if cur_v > best_v:
                        best_v = cur_v
                        best_info = cname
            print(f"    ADVERSARIAL [{sk:16s}]: max achieved = {best_v:+.6f} (on {best_info})")


def test_euler_factT2():
    print("\n" + "=" * 90)
    print("PART 2: TESTING `Euler-factT2` (h_out == h_in, WITHOUT forcing h_out == p_i!) ON 150 TOURNAMENTS")
    print("=" * 90)
    rng = random.Random(20270461)
    fails = 0
    for tr in range(150):
        n = rng.choice([6, 7, 8, 9, 10])
        A = np.eye(n, dtype=int)
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < 0.5: A[i, j] = 1
                else: A[j, i] = 1
        sc = rng.choice([0.0, 2.0, 5.0])
        w = np.array([math.exp(rng.uniform(-sc, sc)) for _ in range(n)])
        w /= w.sum()
        # Solve Euler-factT2 feasibility
        arcs = [(a, b) for a in range(n) for b in range(n) if a != b and A[a, b] == 1]
        arc_idx = {e: idx for idx, e in enumerate(arcs)}
        non_arcs = [(i, k) for i in range(n) for k in range(n) if i != k and A[i, k] == 0]
        m_E = len(arcs)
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
        nk_to_f = [[] for _ in range(len(non_arcs))]
        e_to_f = [[] for _ in range(m_E)]
        for fi, (nk_i, ei) in enumerate(t1_edges):
            nk_to_f[nk_i].append(fi); e_to_f[ei].append(fi)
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
        eq_r = [0] * n
        eq_c = list(range(n))
        eq_v = [1.0] * n
        er = 1
        for i in range(n):
            for a in range(n):
                if a != i and A[i, a] == 1:
                    eq_r.append(er); eq_c.append(off_h + arc_idx[(i, a)]); eq_v.append(1.0)
                if a != i and A[a, i] == 1:
                    eq_r.append(er); eq_c.append(off_h + arc_idx[(a, i)]); eq_v.append(-1.0)
            er += 1
        res = linprog(
            np.zeros(nv),
            A_ub=csc_matrix((ub_v, (ub_r, ub_c)), shape=(row, nv)),
            b_ub=np.zeros(row),
            A_eq=csc_matrix((eq_v, (eq_r, eq_c)), shape=(er, nv)),
            b_eq=np.array([1.0] + [0.0] * n),
            bounds=[(0.0, 1.0)] * n + [(0.0, None)] * (m_F + m_E),
            method="highs",
        )
        if not res.success:
            fails += 1
    print(f"  Euler-factT2 (circulation h, free p >= 0): fails = {fails} / 150")


if __name__ == "__main__":
    t0 = time.time()
    test_fisher_games()
    test_euler_factT2()
    print(f"\nDone in {time.time() - t0:.2f}s.")
