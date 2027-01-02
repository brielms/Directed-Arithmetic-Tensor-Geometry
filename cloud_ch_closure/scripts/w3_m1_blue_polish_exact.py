#!/usr/bin/env python3
"""Polish exact rational LP primal witnesses via exact SymPy rational linear algebra on active basis
(so EVERY inequality holds with EXACT Fraction <= 0, ZERO rounding tolerance!) and verify all
Farkas certificates for the 6 SC n=5 tournaments!

Run with venv python -B.
"""

from __future__ import annotations

import itertools
import json
import os
from fractions import Fraction

import numpy as np
import sympy as sp
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

from w3_m1_blue_relaxation import build_univ_struct

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))


def exact_rational_lp_vertex(A_ub_q: list[list[Fraction]], b_ub_q: list[Fraction], c_q: list[Fraction], bounds_q: list[tuple[Fraction | None, Fraction | None]]):
    """Solve LP in float with HiGHS, identify tight constraints/bounds, and solve the exact rational
    linear system with SymPy to get the EXACT rational basic optimal solution!"""
    m = len(A_ub_q)
    nv = len(c_q)
    A_ub = np.array([[float(x) for x in row] for row in A_ub_q], dtype=float)
    b_ub = np.array([float(x) for x in b_ub_q], dtype=float)
    c = np.array([float(x) for x in c_q], dtype=float)
    bnds = [(None if lo is None else float(lo), None if hi is None else float(hi)) for lo, hi in bounds_q]
    res = linprog(c, A_ub=csc_matrix(A_ub), b_ub=b_ub, bounds=bnds, method="highs")
    assert res.success, f"LP failed: {res.message}"
    x_flt = res.x

    # Collect active equations: tight variable bounds + tight A_ub rows!
    eq_rows = []
    eq_rhs = []
    for j in range(nv):
        lo, hi = bounds_q[j]
        if lo is not None and abs(x_flt[j] - float(lo)) < 1e-8:
            row = [sp.Integer(0)] * nv
            row[j] = sp.Integer(1)
            eq_rows.append(row)
            eq_rhs.append(sp.Rational(lo.numerator, lo.denominator))
        elif hi is not None and abs(x_flt[j] - float(hi)) < 1e-8:
            row = [sp.Integer(0)] * nv
            row[j] = sp.Integer(1)
            eq_rows.append(row)
            eq_rhs.append(sp.Rational(hi.numerator, hi.denominator))

    slacks = b_ub - A_ub @ x_flt
    # Order tight inequalities by smallest |slack|
    tight_idx = [i for i in range(m) if abs(slacks[i]) < 1e-7]
    tight_idx.sort(key=lambda i: abs(slacks[i]))
    for i in tight_idx:
        eq_rows.append([sp.Rational(x.numerator, x.denominator) for x in A_ub_q[i]])
        eq_rhs.append(sp.Rational(b_ub_q[i].numerator, b_ub_q[i].denominator))

    # Build a full-rank nv x nv subset via greedy float QR / rank check, then solve EXACTLY over Q!
    M_flt = np.array([[float(v) for v in r] for r in eq_rows], dtype=float)
    chosen = []
    # Use incremental Gram-Schmidt / SVD rank test
    Q_basis = np.zeros((0, nv))
    for r_idx in range(len(eq_rows)):
        v = M_flt[r_idx].copy()
        if Q_basis.shape[0] > 0:
            v = v - (Q_basis @ v) @ Q_basis
        nrm = float(np.linalg.norm(v))
        if nrm > 1e-8:
            Q_basis = np.vstack([Q_basis, v / nrm])
            chosen.append(r_idx)
            if len(chosen) == nv:
                break

    if len(chosen) == nv:
        M_sp = sp.Matrix([eq_rows[i] for i in chosen])
        rhs_sp = sp.Matrix([eq_rhs[i] for i in chosen])
        sol_sp = M_sp.LUsolve(rhs_sp)
        x_q = [Fraction(int(sol_sp[j].p), int(sol_sp[j].q)) for j in range(nv)]
    else:
        # Underdetermined active face -> pin remaining free vars to exact rational approximations!
        # Find pivot columns of M_sp
        M_sp = sp.Matrix([eq_rows[i] for i in chosen])
        _, pivots = M_sp.rref()
        piv_set = set(pivots)
        for j in range(nv):
            if j not in piv_set:
                row = [sp.Integer(0)] * nv
                row[j] = sp.Integer(1)
                rj = Fraction(x_flt[j]).limit_denominator(1000)
                eq_rows.append(row)
                eq_rhs.append(sp.Rational(rj.numerator, rj.denominator))
                chosen.append(len(eq_rows) - 1)
        M_sp2 = sp.Matrix([eq_rows[i] for i in chosen])
        rhs_sp2 = sp.Matrix([eq_rhs[i] for i in chosen])
        sol_sp = M_sp2.LUsolve(rhs_sp2)
        x_q = [Fraction(int(sol_sp[j].p), int(sol_sp[j].q)) for j in range(nv)]

    # Verify EXACT feasibility!
    for j in range(nv):
        lo, hi = bounds_q[j]
        assert lo is None or x_q[j] >= lo, f"Bound lo failed at {j}: {x_q[j]} < {lo}"
        assert hi is None or x_q[j] <= hi, f"Bound hi failed at {j}: {x_q[j]} > {hi}"
    for i in range(m):
        lhs = sum((A_ub_q[i][j] * x_q[j] for j in range(nv) if A_ub_q[i][j] != 0), Fraction(0))
        assert lhs <= b_ub_q[i], f"Ineq {i} failed: {lhs} > {b_ub_q[i]}"
    return x_q


def solve_exact_primal_restricted(A: np.ndarray, w_int: list[int], mode: str):
    """Build exact Fraction LP matrices and solve exact rational vertex!"""
    n = A.shape[0]
    E, e_idx, N_non, n_idx, edges, _ = build_univ_struct(A)
    m_E = len(E)
    m_N = len(N_non)
    arcs = [(i, a) for i in range(n) for a in range(n) if i != a and A[i, a] == 1]

    off_z = 1
    off_y = 1 + m_E
    off_phi = 1 + m_E + m_N
    off_psi = off_phi + n
    nv = (off_psi + n) if mode == "eulerT2" else (1 + m_E + m_N)

    A_ub_q = []
    b_ub_q = []

    for i in range(n):
        row = [Fraction(0)] * nv
        row[0] = Fraction(1)
        for j in range(n):
            if (i, j) in e_idx:
                if mode == "force_self0" and A[i, j] == 0:
                    continue
                row[off_z + e_idx[(i, j)]] = Fraction(-w_int[j])
        for nk_i, (ii, k) in enumerate(N_non):
            if ii == i:
                if mode == "force_self0" and (i, k) in e_idx:
                    continue
                row[off_y + nk_i] = Fraction(w_int[k])
        if mode == "eulerT2":
            row[off_phi + i] = Fraction(-1)
            row[off_psi + i] = Fraction(-1)
        A_ub_q.append(row)
        b_ub_q.append(Fraction(0))

    for nk_i, ei, ft in edges:
        i, k = N_non[nk_i]
        if mode == "T1_only" and ft == 2:
            continue
        if mode == "T2_only" and ft == 1:
            continue
        if mode == "force_self0" and (i, k) in e_idx:
            continue
        if mode in ("factT2", "eulerT2") and ft == 2:
            continue
        row = [Fraction(0)] * nv
        row[off_z + ei] = Fraction(1)
        row[off_y + nk_i] = Fraction(-1)
        A_ub_q.append(row)
        b_ub_q.append(Fraction(0))

    if mode in ("factT2", "eulerT2"):
        for (i, a) in arcs:
            row = [Fraction(0)] * nv
            has_term = False
            for b in range(n):
                if (a, b) in e_idx and A[i, b] == 0:
                    has_term = True
                    row[off_z + e_idx[(a, b)]] += Fraction(w_int[b])
                    row[off_y + n_idx[(i, b)]] -= Fraction(w_int[b])
            if mode == "eulerT2":
                row[off_phi + i] = Fraction(1)
                row[off_psi + a] = Fraction(1)
                has_term = True
            if has_term:
                A_ub_q.append(row)
                b_ub_q.append(Fraction(0))

    c_q = [Fraction(0)] * nv
    c_q[0] = Fraction(-1)
    bounds_q: list[tuple[Fraction | None, Fraction | None]] = [(None, None)] + [(Fraction(0), Fraction(1))] * m_E + [(Fraction(0), None)] * m_N
    if mode == "eulerT2":
        bounds_q += [(None, None)] * (2 * n)

    x_q = exact_rational_lp_vertex(A_ub_q, b_ub_q, c_q, bounds_q)
    t_val = x_q[0]
    assert t_val > 0, f"Expected strictly positive t for {mode}, got {t_val}"
    z_q = {E[ei]: x_q[off_z + ei] for ei in range(m_E) if x_q[off_z + ei] != 0}
    y_q = {N_non[ni]: x_q[off_y + ni] for ni in range(m_N) if x_q[off_y + ni] != 0}
    extra = {}
    if mode == "eulerT2":
        extra["phi"] = [x_q[off_phi + i] for i in range(n)]
        extra["psi"] = [x_q[off_psi + i] for i in range(n)]
    return t_val, z_q, y_q, extra


def main():
    with open(os.path.join(SCRIPT_DIR, "w3_m1_blue_certs.json")) as f:
        certs = json.load(f)

    # Polish H_2 factT2 exact rational witness!
    H2 = np.array(certs["H2_factT2_sep"]["A"], dtype=int)
    w_H2 = certs["H2_factT2_sep"]["w"]
    t_f2, z_f2, y_f2, _ = solve_exact_primal_restricted(H2, w_H2, "factT2")
    print(f"[EXACT Q] H_2 factT2 refutation: t = {t_f2} (~ {float(t_f2):.6f}), |z|={len(z_f2)}, |y|={len(y_f2)}")
    certs["H2_factT2_sep"]["factT2_t"] = [t_f2.numerator, t_f2.denominator]
    certs["H2_factT2_sep"]["factT2_z"] = [[a, b, v.numerator, v.denominator] for (a, b), v in sorted(z_f2.items())]
    certs["H2_factT2_sep"]["factT2_y"] = [[i, k, v.numerator, v.denominator] for (i, k), v in sorted(y_f2.items())]

    # Polish obs6^op eulerT2 exact rational witness!
    obs6_op = np.array(certs["obs6op_k4_and_eulerT2"]["A"], dtype=int)
    w_obs = certs["obs6op_k4_and_eulerT2"]["w"]
    t_eu, z_eu, y_eu, ex_eu = solve_exact_primal_restricted(obs6_op, w_obs, "eulerT2")
    print(f"[EXACT Q] obs6^op eulerT2 refutation: t = {t_eu} (~ {float(t_eu):.6f})")
    certs["obs6op_k4_and_eulerT2"]["eulerT2_t"] = [t_eu.numerator, t_eu.denominator]
    certs["obs6op_k4_and_eulerT2"]["eulerT2_z"] = [[a, b, v.numerator, v.denominator] for (a, b), v in sorted(z_eu.items())]
    certs["obs6op_k4_and_eulerT2"]["eulerT2_y"] = [[i, k, v.numerator, v.denominator] for (i, k), v in sorted(y_eu.items())]
    certs["obs6op_k4_and_eulerT2"]["eulerT2_phi"] = [[v.numerator, v.denominator] for v in ex_eu["phi"]]
    certs["obs6op_k4_and_eulerT2"]["eulerT2_psi"] = [[v.numerator, v.denominator] for v in ex_eu["psi"]]

    # Polish obs6 T2_only, G6_bip T1/T2, T11_blowup T1/T2, C4 self0!
    obs6 = np.array(certs["obs6_T2only_fail"]["A"], dtype=int)
    t_o6, z_o6, y_o6, _ = solve_exact_primal_restricted(obs6, [1] * 6, "T2_only")
    print(f"[EXACT Q] obs6 (unif) T2_only refutation: t = {t_o6}")
    certs["obs6_T2only_fail"]["t"] = [t_o6.numerator, t_o6.denominator]
    certs["obs6_T2only_fail"]["z"] = [[a, b, v.numerator, v.denominator] for (a, b), v in sorted(z_o6.items())]

    G6 = np.array(certs["G6_bip_both_fail"]["A"], dtype=int)
    w_g6 = certs["G6_bip_both_fail"]["w"]
    t1_g6, z1_g6, _, _ = solve_exact_primal_restricted(G6, w_g6, "T1_only")
    t2_g6, z2_g6, _, _ = solve_exact_primal_restricted(G6, w_g6, "T2_only")
    print(f"[EXACT Q] G6_bip: T1_only t = {t1_g6}, T2_only t = {t2_g6}")
    certs["G6_bip_both_fail"]["T1_t"] = [t1_g6.numerator, t1_g6.denominator]
    certs["G6_bip_both_fail"]["T1_z"] = [[a, b, v.numerator, v.denominator] for (a, b), v in sorted(z1_g6.items())]
    certs["G6_bip_both_fail"]["T2_t"] = [t2_g6.numerator, t2_g6.denominator]
    certs["G6_bip_both_fail"]["T2_z"] = [[a, b, v.numerator, v.denominator] for (a, b), v in sorted(z2_g6.items())]

    G11 = np.array(certs["T11_blowup_both_fail"]["A"], dtype=int)
    w_g11 = certs["T11_blowup_both_fail"]["w"]
    t1_11, z1_11, _, _ = solve_exact_primal_restricted(G11, w_g11, "T1_only")
    t2_11, z2_11, _, _ = solve_exact_primal_restricted(G11, w_g11, "T2_only")
    print(f"[EXACT Q] obs6^op[obs6, 1^5] (n=11 TOURNAMENT): T1_only t = {t1_11}, T2_only t = {t2_11}")
    certs["T11_blowup_both_fail"]["T1_t"] = [t1_11.numerator, t1_11.denominator]
    certs["T11_blowup_both_fail"]["T1_z"] = [[a, b, v.numerator, v.denominator] for (a, b), v in sorted(z1_11.items())]
    certs["T11_blowup_both_fail"]["T2_t"] = [t2_11.numerator, t2_11.denominator]
    certs["T11_blowup_both_fail"]["T2_z"] = [[a, b, v.numerator, v.denominator] for (a, b), v in sorted(z2_11.items())]

    # Also extract exact integer Farkas certificates for ALL 6 SC n=5 tournaments!
    pairs = [(i, j) for i in range(5) for j in range(i + 1, 5)]
    seen = set()
    sc_reps = []
    for mask in range(1 << 10):
        A = np.eye(5, dtype=int)
        for bit, (i, j) in enumerate(pairs):
            if (mask >> bit) & 1:
                A[i, j] = 1
            else:
                A[j, i] = 1
        sc = True
        for s in range(5):
            vis = {s}; q = [s]
            while q:
                u = q.pop()
                for v in range(5):
                    if A[u, v] and v not in vis:
                        vis.add(v); q.append(v)
            if len(vis) < 5:
                sc = False; break
        if not sc:
            continue
        best_key = None
        for perm in itertools.permutations(range(5)):
            key = tuple(int(A[perm[i], perm[j]]) for i, j in pairs)
            if best_key is None or key < best_key:
                best_key = key
        if best_key not in seen:
            seen.add(best_key)
            sc_reps.append(A)

    n5_farkas = []
    for idx, A in enumerate(sc_reps):
        ineqs_per_v = []
        for i in range(5):
            Np = [j for j in range(5) if j != i and A[i, j] == 1]
            Nm = {j for j in range(5) if j != i and A[j, i] == 1}
            v_ineqs = []
            for r in range(1, len(Np) + 1):
                for X in itertools.combinations(Np, r):
                    Y = {k for k in Nm if any(A[x, k] == 1 for x in X)}
                    vec = [0] * 5
                    for x in X:
                        vec[x] += 1
                    for y in Y:
                        vec[y] -= 1
                    v_ineqs.append(vec)
            ineqs_per_v.append(v_ineqs)
        # For each tuple, find nonnegative integer vector lam (sum >= 1) such that lam^T M <= 0 entrywise!
        # Wait: by Farkas, exists lam >= 0, sum lam = 1, M^T lam <= 0!
        tuple_lams = []
        for tup in itertools.product(*ineqs_per_v):
            M = np.array(tup, dtype=float)  # 5 x 5
            # Solve M^T lam <= 0, sum lam = 1, lam >= 0
            res = linprog(np.zeros(5), A_ub=M.T, b_ub=np.zeros(5), A_eq=np.ones((1, 5)), b_eq=np.array([1.0]),
                          bounds=[(0.0, 1.0)] * 5, method="highs")
            assert res.success
            lam_r = [Fraction(x).limit_denominator(100) for x in res.x]
            # Scale to positive integers
            lcm = 1
            for x in lam_r:
                lcm = lcm * x.denominator // np.gcd(lcm, x.denominator)
            lam_int = [int(x * lcm) for x in lam_r]
            assert sum(lam_int) > 0 and all(v >= 0 for v in lam_int)
            # Exact integer check: sum_i lam_int[i] * tup[i][j] <= 0 for all j!
            for j in range(5):
                assert sum(lam_int[i] * tup[i][j] for i in range(5)) <= 0, f"Farkas check failed on #{idx}!"
            tuple_lams.append(lam_int)
        n5_farkas.append({"A": A.tolist(), "lams": tuple_lams})
        print(f"[EXACT Z] SC_T5 #{idx}: ALL {len(tuple_lams):3d} Hall-violation tuples killed by exact integer Farkas certificates!")
    certs["n5_sc_tournaments_T1_farkas"] = n5_farkas

    with open(os.path.join(SCRIPT_DIR, "w3_m1_blue_certs.json"), "w") as f:
        json.dump(certs, f)
    print("Polished ALL exact rational & integer certificates successfully!")


if __name__ == "__main__":
    main()
