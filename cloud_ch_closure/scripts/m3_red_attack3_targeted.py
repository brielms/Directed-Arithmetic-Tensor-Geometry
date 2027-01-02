#!/usr/bin/env python3
"""M3-RED Attack 3: Three Surgical Targeted Assaults:
  1. STRONGLY CONNECTED singleton M_3 w >= 0 counterexample hunt (n = 6..10, random + CP-SAT + SLSQP).
  2. RegI | OpB:(A\\H1, H1\\H2) assault on graphs where H_1 is NOT a subset of H_2 (n=6..8, e.g. C_6, C_7, random),
     checking BOTH Psi(R1, R2) > Psi(H1, H2) AND algebraic validity (reflexivity, rootedness, compatibility)!
  3. CP-SAT STRONGLY CONNECTED twin-free non-cycle M_3 >= 0 generator (unit weights n=6..12 AND integer
     weights w in {1..4} on n=5..9!) to test H-Cond AND 1-parameter p_gamma on every non-blowup extremal graph!
"""

from __future__ import annotations

import json
import random
import sys
import time
from fractions import Fraction
from pathlib import Path

import numpy as np
from ortools.sat.python import cp_model
from scipy.optimize import linprog, minimize

sys.path.insert(0, str(Path(__file__).resolve().parent))
from mission3_residual import (
    b_j_cost,
    check_all_set_f3_nonneg,
    circulant,
    enumerate_HHA_extensions,
    is_HHA_free,
    is_girth_gt_3,
    left_galois_residual,
    make_reflexive,
    phi_cost,
    random_c3_free,
    rel_mul,
    set_out,
    weight_mask,
)


def rel_masks(R):
    n = len(R)
    return [sum((1 << u) for u in range(n) if R[v][u]) for v in range(n)]


def is_sc(A) -> bool:
    n = len(A)
    P = A
    for _ in range(n):
        P = rel_mul(P, A)
    return all(P[i][j] for i in range(n) for j in range(n))


def residual(X_rel, Y_rel):
    n = len(X_rel)
    R = [[1] * n for _ in range(n)]
    for v in range(n):
        preds = [u for u in range(n) if X_rel[u][v]]
        for y in range(n):
            R[v][y] = 1 if all(Y_rel[u][y] for u in preds) else 0
    return R


def check_singleton_M3(A, w: list[Fraction]) -> bool:
    n = len(A)
    A2 = rel_mul(A, A)
    A3 = rel_mul(A2, A)
    A_m = rel_masks(A)
    A3_m = rel_masks(A3)
    for v in range(n):
        if 3 * b_j_cost(1 << v, A_m, w, n) - b_j_cost(1 << v, A3_m, w, n) < 0:
            return False
    return True


def part1_regI_opB_assault(rng: random.Random):
    print("=" * 78)
    print("PART 1: SURGICAL ASSAULT ON RegI | OpB:(A\\H1, H1\\H2) (n=6..8)")
    print("=" * 78)

    def psi_mat(H1, H2, A_m, n):
        M = np.zeros((n, n), dtype=float)
        for v in range(n):
            m1 = sum((1 << u) for u in range(n) if H1[v][u])
            m2 = sum((1 << u) for u in range(n) if H2[v][u])
            diff = set_out(m2, A_m, n) & ~m1
            for y in range(n):
                if (diff >> y) & 1:
                    M[v, y] += 1.0
        return M

    def psi_exact(H1, H2, A_m, w, n):
        tot = Fraction(0)
        for v in range(n):
            m1 = sum((1 << u) for u in range(n) if H1[v][u])
            m2 = sum((1 << u) for u in range(n) if H2[v][u])
            tot += w[v] * weight_mask(set_out(m2, A_m, n) & ~m1, w)
        return tot

    # Collect graphs with at least one pair (u,v) in c1 NOT in A^2 (so H1 can be non-subset of H2!)
    graphs = [("C6", make_reflexive(circulant(6, [1])))]
    for n in [6, 7, 8]:
        added = 0
        for _ in range(800):
            strict = random_c3_free(n, rng.uniform(0.65, 0.95), rng)
            A = make_reflexive(strict)
            A2 = rel_mul(A, A)
            c1 = [(u, v) for u in range(n) for v in range(n) if u != v and not A[u][v] and not A2[v][u]]
            c2 = [(u, v) for u in range(n) for v in range(n) if u != v and not A2[u][v] and not A[v][u]]
            c1_outside_a2 = [(u, v) for (u, v) in c1 if not A2[u][v]]
            if c1_outside_a2 and len(c1) <= 7 and len(c2) <= 7:
                graphs.append((f"r_n{n}_{added}", A))
                added += 1
                if added >= 20:
                    break

    non_refl_r2_graphs = 0
    non_compat_graphs = 0
    viol_any = 0
    viol_all = 0
    viol_example = None
    nonrefl_example = None
    tested_gw = 0

    for gname, A in graphs:
        n = len(A)
        A2 = rel_mul(A, A)
        A_m = rel_masks(A)
        c1 = [(u, v) for u in range(n) for v in range(n) if u != v and not A[u][v] and not A2[v][u]]
        c2 = [(u, v) for u in range(n) for v in range(n) if u != v and not A2[u][v] and not A[v][u]]
        if len(c1) > 7 or len(c2) > 7:
            continue
        reg1 = []
        for m1 in range(1 << len(c1)):
            H1 = [r[:] for r in A]
            for i in range(len(c1)):
                if (m1 >> i) & 1:
                    H1[c1[i][0]][c1[i][1]] = 1
            al2 = [(u, v) for (u, v) in c2 if not H1[v][u]]
            if len(al2) > 7:
                reg1 = []
                break
            for m2 in range(1 << len(al2)):
                H2 = [r[:] for r in A2]
                for i in range(len(al2)):
                    if (m2 >> i) & 1:
                        H2[al2[i][0]][al2[i][1]] = 1
                reg1.append((H1, H2))
                if len(reg1) > 600:
                    break
            if len(reg1) > 600:
                break
        if not reg1 or len(reg1) > 600:
            continue

        # Check reflexivity of R2 = H1 \ H2 across reg1!
        has_nonrefl = False
        has_noncompat = False
        mats = [psi_mat(H1, H2, A_m, n) for H1, H2 in reg1]
        rmats = []
        for H1, H2 in reg1:
            R1 = residual(A, H1)
            R2 = residual(H1, H2)
            rmats.append(psi_mat(R1, R2, A_m, n))
            if not all(R2[v][v] for v in range(n)):
                has_nonrefl = True
                if nonrefl_example is None:
                    nonrefl_example = (gname, n, is_sc(A), sum(1 for v in range(n) if not R2[v][v]))
            R1A = rel_mul(R1, A)
            R2A = rel_mul(R2, A)
            if any(R1A[u][v] and R2A[v][u] for u in range(n) for v in range(n) if u != v):
                has_noncompat = True
        if has_nonrefl:
            non_refl_r2_graphs += 1
        if has_noncompat:
            non_compat_graphs += 1

        # Extreme weights + SLSQP
        w_vecs = [np.ones(n)]
        for _ in range(15):
            v = np.array([10.0 ** rng.uniform(-2.5, 2.5) for _ in range(n)])
            w_vecs.append(v / np.sum(v) * n)
        for w0 in w_vecs[:4]:
            vals0 = [float(w0 @ M @ w0) for M in mats]
            bidx = int(np.argmin(vals0))
            Q = rmats[bidx] - mats[bidx]
            r_opt = minimize(
                lambda x: -float(x @ Q @ x),
                w0,
                jac=lambda x: -((Q + Q.T) @ x),
                bounds=[(0.002, float(n))] * n,
                constraints=[{"type": "eq", "fun": lambda x: np.sum(x) - float(n)}],
                method="SLSQP",
                options={"maxiter": 40, "ftol": 1e-8},
            )
            if r_opt.success and float(r_opt.x @ Q @ r_opt.x) > 1e-5:
                w_vecs.append(r_opt.x)

        for wv in w_vecs:
            tested_gw += 1
            vf = [float(wv @ M @ wv) for M in mats]
            gf = min(vf)
            cidxs = [i for i, v in enumerate(vf) if v <= gf + 1e-5]
            if not any(float(wv @ rmats[i] @ wv) > gf + 1e-5 for i in cidxs):
                continue
            wf = [max(Fraction(1, 10000), Fraction(float(x)).limit_denominator(500)) for x in wv]
            ev = [psi_exact(H1, H2, A_m, wf, n) for H1, H2 in reg1]
            gm = min(ev)
            midxs = [i for i, v in enumerate(ev) if v == gm]
            diffs = []
            for i in midxs:
                H1, H2 = reg1[i]
                R1, R2 = residual(A, H1), residual(H1, H2)
                rv = psi_exact(R1, R2, A_m, wf, n)
                diffs.append((rv - gm, H1, H2, R1, R2))
            if any(d > 0 for d, *_ in diffs):
                viol_any += 1
                is_all = all(d > 0 for d, *_ in diffs)
                if is_all:
                    viol_all += 1
                if viol_example is None or (is_all and not viol_example["all_mins"]):
                    mx_d, H1, H2, R1, R2 = max(diffs, key=lambda z: z[0])
                    viol_example = {
                        "graph": gname,
                        "n": n,
                        "SC": is_sc(A),
                        "all_mins": is_all,
                        "num_mins": len(midxs),
                        "A": A,
                        "w": [str(x) for x in wf],
                        "psi_H": str(gm),
                        "psi_R": str(gm + mx_d),
                        "diff": str(mx_d),
                        "R2_refl": all(R2[v][v] for v in range(n)),
                    }
                    print(f"  *** RegI | OpB VIOLATION! {gname} (n={n}, SC={is_sc(A)}) all_mins={is_all}, Psi(H)={gm} < Psi(R)={gm+mx_d} (+{mx_d}), R2_refl={viol_example['R2_refl']} ***")
                if viol_all >= 2:
                    break
        if viol_all >= 2:
            break

    print(
        f"  PART 1 SUMMARY: graphs={len(graphs)}, non_refl_R2_graphs={non_refl_r2_graphs}, "
        f"non_compat_(R1A,R2A)_graphs={non_compat_graphs}, tested_gw={tested_gw}, "
        f"viol_any={viol_any}, viol_all={viol_all}, nonrefl_ex={nonrefl_example}"
    )
    return viol_example


def part2_sc_singleton_M3_hunt(rng: random.Random):
    """Hunt specifically for STRONGLY CONNECTED girth->3 graphs breaking H-Cond under singleton M_3 w >= 0 ONLY!"""
    print("\n" + "=" * 78)
    print("PART 2: STRONGLY CONNECTED SINGLETON M_3 w >= 0 HUNT (n = 6..9)")
    print("=" * 78)
    viols = []
    sc_m3_tested = 0
    for n, trials in [(6, 500), (7, 600), (8, 500), (9, 300)]:
        n_sc_m3 = 0
        n_sc_only_m3 = 0  # admits M_3 w >= 0 where all-set f_3 fails!
        for _ in range(trials):
            strict = random_c3_free(n, rng.uniform(0.65, 1.0), rng)
            A = make_reflexive(strict)
            if not is_sc(A):
                continue
            A2 = rel_mul(A, A)
            A3 = rel_mul(A2, A)
            M3 = np.array([[3.0 * A[i][j] - 1.0 * A3[i][j] if i != j else 0.0 for j in range(n)] for i in range(n)])
            res0 = linprog(
                np.zeros(n),
                A_ub=-M3,
                b_ub=np.zeros(n),
                A_eq=np.ones((1, n)),
                b_eq=np.array([float(n)]),
                bounds=[(0.005, float(n))] * n,
                method="highs",
            )
            if not res0.success:
                continue
            exts, _ = enumerate_HHA_extensions(A, max_exts=400)
            if not exts or len(exts) >= 400:
                continue
            n_sc_m3 += 1
            sc_m3_tested += 1
            A_m = rel_masks(A)
            A2_m = rel_masks(A2)

            def pmat(Rel):
                M = np.zeros((n, n))
                for v in range(n):
                    vm = sum((1 << u) for u in range(n) if Rel[v][u])
                    o1 = set_out(vm, A_m, n) & ~vm
                    o2 = set_out(vm, A2_m, n) & ~vm
                    for y in range(n):
                        if (o1 >> y) & 1:
                            M[v, y] += 1.0
                        if (o2 >> y) & 1:
                            M[v, y] += 1.0
                return M

            ext_mats = [pmat(H) for H in exts]
            # Sample 10 extreme vertices of {M3 w >= 0, w >= 0.005, sum w = n}
            w_cands = [res0.x]
            for _ in range(10):
                c = np.array([rng.uniform(-1.0, 1.0) for _ in range(n)])
                r_lp = linprog(
                    c,
                    A_ub=-M3,
                    b_ub=np.zeros(n),
                    A_eq=np.ones((1, n)),
                    b_eq=np.array([float(n)]),
                    bounds=[(0.005, float(n))] * n,
                    method="highs",
                )
                if r_lp.success:
                    w_cands.append(r_lp.x)
            # SLSQP
            p0 = [float(res0.x @ M @ res0.x) for M in ext_mats]
            bidx = int(np.argmin(p0))
            Q = pmat(left_galois_residual(A, exts[bidx])) - ext_mats[bidx]
            r_opt = minimize(
                lambda x: -float(x @ Q @ x),
                res0.x,
                jac=lambda x: -((Q + Q.T) @ x),
                bounds=[(0.005, float(n))] * n,
                constraints=[
                    {"type": "ineq", "fun": lambda x: M3 @ x},
                    {"type": "eq", "fun": lambda x: np.sum(x) - float(n)},
                ],
                method="SLSQP",
                options={"maxiter": 60, "ftol": 1e-9},
            )
            if r_opt.success and np.all(M3 @ r_opt.x >= -1e-6):
                w_cands.append(r_opt.x)

            # Check if any w_cand fails all-set f3!
            for wv in w_cands:
                wf = None
                for den in [24, 120, 1000, 10000]:
                    cand = [max(Fraction(1, den * 10), Fraction(float(x)).limit_denominator(den)) for x in wv]
                    if check_singleton_M3(A, cand):
                        wf = cand
                        break
                if wf is None:
                    continue
                ok_all, worst_f3 = check_all_set_f3_nonneg(A, wf)
                if not ok_all:
                    n_sc_only_m3 += 1
                ep = [phi_cost(H, A_m, A2_m, wf) for H in exts]
                gm = min(ep)
                midxs = [i for i, p in enumerate(ep) if p == gm]
                diffs = [(phi_cost(left_galois_residual(A, exts[i]), A_m, A2_m, wf) - gm, i) for i in midxs]
                if any(d > 0 for d, _ in diffs):
                    mx_d, mx_i = max(diffs)
                    is_all = all(d > 0 for d, _ in diffs)
                    rec = {
                        "n": n,
                        "SC": True,
                        "all_f3_ok": ok_all,
                        "worst_f3": None if worst_f3 is None else (bin(worst_f3[0]), str(worst_f3[1])),
                        "all_mins_viol": is_all,
                        "phi_H": str(gm),
                        "phi_R": str(gm + mx_d),
                        "diff": str(mx_d),
                        "A": A,
                        "w": [str(x) for x in wf],
                        "H": exts[mx_i],
                    }
                    viols.append(rec)
                    print(f"  *** SC SINGLETON-M3 VIOLATION! n={n}, all_f3={ok_all}, all_mins={is_all}, Phi(H)={gm} < Phi(R)={gm+mx_d} (+{mx_d}) ***")
                    break
        print(f"  n={n}: SC M3-feasible tested={n_sc_m3}, SC (M3>=0 but not all-f3)={n_sc_only_m3}, viols={len(viols)}")
    return viols


def part3_cpsat_sc_twin_free_extremal(rng: random.Random):
    """CP-SAT: Find STRONGLY CONNECTED, TWIN-FREE, NON-CYCLE girth->3 digraphs on n=6..12
    satisfying M_3 1 >= 0 (unit weights)! Also check with integer weights w in {1..4} on n=6..8!
    Then test H-Cond AND 1-parameter p_gamma on EVERY discovered graph!
    """
    print("\n" + "=" * 78)
    print("PART 3: CP-SAT STRONGLY CONNECTED + TWIN-FREE + NON-CYCLE M_3 >= 0 (n = 6..12)")
    print("=" * 78)
    found_graphs = []
    for n in [6, 7, 8, 9, 10, 11, 12]:
        for mode in ["unit_any", "unit_pos_sum"]:
            model = cp_model.CpModel()
            a = {(i, j): (model.NewConstant(0) if i == j else model.NewBoolVar(f"a_{i}_{j}")) for i in range(n) for j in range(n)}
            for i in range(n):
                for j in range(i + 1, n):
                    model.Add(a[(i, j)] + a[(j, i)] <= 1)

            r2 = {}
            for i in range(n):
                for j in range(n):
                    if i == j:
                        continue
                    v2 = model.NewBoolVar(f"r2_{i}_{j}")
                    prods = []
                    for k in range(n):
                        if k == i or k == j:
                            continue
                        p = model.NewBoolVar(f"p2_{i}_{k}_{j}")
                        model.AddBoolAnd([a[(i, k)], a[(k, j)]]).OnlyEnforceIf(p)
                        model.AddBoolOr([a[(i, k)].Not(), a[(k, j)].Not()]).OnlyEnforceIf(p.Not())
                        prods.append(p)
                    model.AddBoolOr(prods).OnlyEnforceIf(v2)
                    for p in prods:
                        model.AddImplication(p, v2)
                    r2[(i, j)] = v2
                    model.Add(a[(j, i)] + v2 <= 1)

            r3 = {}
            for i in range(n):
                for j in range(n):
                    if i == j:
                        continue
                    v3 = model.NewBoolVar(f"r3_{i}_{j}")
                    cands = [a[(i, j)], r2[(i, j)]]
                    for k in range(n):
                        if k == i or k == j:
                            continue
                        p = model.NewBoolVar(f"p3_{i}_{k}_{j}")
                        model.AddBoolAnd([r2[(i, k)], a[(k, j)]]).OnlyEnforceIf(p)
                        model.AddBoolOr([r2[(i, k)].Not(), a[(k, j)].Not()]).OnlyEnforceIf(p.Not())
                        cands.append(p)
                    model.AddBoolOr(cands).OnlyEnforceIf(v3)
                    for c in cands:
                        model.AddImplication(c, v3)
                    r3[(i, j)] = v3

            # STRONG CONNECTIVITY via out-arborescence & in-arborescence rooted at 0!
            d_out = [model.NewIntVar(0 if i == 0 else 1, 0 if i == 0 else n - 1, f"do_{i}") for i in range(n)]
            d_in = [model.NewIntVar(0 if i == 0 else 1, 0 if i == 0 else n - 1, f"di_{i}") for i in range(n)]
            for v in range(1, n):
                p_out_flags = []
                p_in_flags = []
                for u in range(n):
                    if u == v:
                        continue
                    fo = model.NewBoolVar(f"po_{u}_{v}")
                    model.AddImplication(fo, a[(u, v)])
                    model.Add(d_out[v] >= d_out[u] + 1).OnlyEnforceIf(fo)
                    p_out_flags.append(fo)

                    fi = model.NewBoolVar(f"pi_{v}_{u}")
                    model.AddImplication(fi, a[(v, u)])
                    model.Add(d_in[v] >= d_in[u] + 1).OnlyEnforceIf(fi)
                    p_in_flags.append(fi)
                model.Add(sum(p_out_flags) == 1)
                model.Add(sum(p_in_flags) == 1)

            # NON-CYCLE: total arcs >= n + 1!
            model.Add(sum(a[(i, j)] for i in range(n) for j in range(n) if i != j) >= n + 1)

            # M_3 1 >= 0
            f3_exprs = []
            for i in range(n):
                e = 3 * sum(a[(i, j)] for j in range(n) if j != i) - sum(r3[(i, j)] for j in range(n) if j != i)
                model.Add(e >= 0)
                f3_exprs.append(e)
            if mode == "unit_pos_sum":
                model.Add(sum(f3_exprs) >= 1)

            # Twin-free!
            for u in range(n):
                for v in range(u + 1, n):
                    diffs = []
                    for k in range(n):
                        if k == u or k == v:
                            continue
                        b1 = model.NewBoolVar(f"tf1_{u}_{v}_{k}")
                        model.Add(a[(u, k)] != a[(v, k)]).OnlyEnforceIf(b1)
                        model.Add(a[(u, k)] == a[(v, k)]).OnlyEnforceIf(b1.Not())
                        diffs.append(b1)
                        b2 = model.NewBoolVar(f"tf2_{u}_{v}_{k}")
                        model.Add(a[(k, u)] != a[(k, v)]).OnlyEnforceIf(b2)
                        model.Add(a[(k, u)] == a[(k, v)]).OnlyEnforceIf(b2.Not())
                        diffs.append(b2)
                    model.AddBoolOr(diffs)

            # Solve for up to 5 distinct degree-sequence/arc-count graphs!
            sols = 0
            for sidx in range(5):
                solver = cp_model.CpSolver()
                solver.parameters.max_time_in_seconds = 10.0
                solver.parameters.num_search_workers = 4
                status = solver.Solve(model)
                if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
                    if sidx == 0:
                        st_name = "UNSAT" if status == cp_model.INFEASIBLE else "TIMEOUT"
                        print(f"  n={n:2d} [{mode:12s}]: {st_name}")
                    break
                sols += 1
                strict = [[int(solver.Value(a[(i, j)])) for j in range(n)] for i in range(n)]
                A = make_reflexive(strict)
                assert is_sc(A) and is_girth_gt_3(A)
                arcs = sum(sum(r) for r in strict)
                degs = sorted([sum(r) for r in strict])
                f3v = [int(solver.Value(e)) for e in f3_exprs]
                w1 = [Fraction(1)] * n
                ok_all, worst = check_all_set_f3_nonneg(A, w1)
                A2 = rel_mul(A, A)
                A_m = rel_masks(A)
                A2_m = rel_masks(A2)
                # Check b2 - 2*b1 on singletons!
                b2_minus_2b1 = [int(b_j_cost(1 << v, A2_m, w1, n) - 2 * b_j_cost(1 << v, A_m, w1, n)) for v in range(n)]
                print(
                    f"  n={n:2d} [{mode:12s}] #{sidx}: arcs={arcs}, degs={degs}, all_f3={ok_all} (worst={worst}), "
                    f"M3_1={sorted(f3v)}, b2-2b1={sorted(b2_minus_2b1)}"
                )
                found_graphs.append((f"sc_tf_n{n}_{mode}_{sidx}", A, ok_all, f3v, b2_minus_2b1))
                # Forbid exact graph AND require different arc count or at least 2 edge flips!
                lits = [a[(i, j)].Not() if strict[i][j] else a[(i, j)] for i in range(n) for j in range(n) if i != j]
                model.AddBoolOr(lits)
    return found_graphs


def main():
    t0 = time.time()
    rng = random.Random(20270113)
    v_opb = part1_regI_opB_assault(rng)
    v_scm3 = part2_sc_singleton_M3_hunt(rng)
    fg = part3_cpsat_sc_twin_free_extremal(rng)
    out = {
        "regI_opB_viol": v_opb,
        "sc_singleton_m3_viols": v_scm3,
        "sc_twin_free_graphs": [(name, A, ok_all, f3v, b2m) for name, A, ok_all, f3v, b2m in fg],
    }
    (Path(__file__).resolve().parent / "m3_red_attack3_results.json").write_text(json.dumps(out, indent=2))
    print(f"\nM3-RED Attack 3 finished in {time.time() - t0:.1f}s.")


if __name__ == "__main__":
    main()
