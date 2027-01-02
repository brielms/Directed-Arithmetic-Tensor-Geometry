#!/usr/bin/env python3
"""M3-RED Attack 2: CP-SAT Adversarial Constructor + Structured Zoo (n = 6..16)
Hunts ruthlessly for counterexamples to Hypothesis H-Cond under BOTH:
  - FULL all-set f_3(X; w) >= 0, AND
  - Singleton M_3 w >= 0.

Uses THREE complementary engines:
  1. CP-SAT Twin-Free Non-Blowup Generator: finds strongly-connected twin-free girth->3 digraphs
     on n=6..12 with M_3 1 >= 0 (both M_3 1 = 0 and sum f_3 > 0), then checks all-set f_3>=0,
     exact global minimizer H (via enumeration or CP-SAT), and SLSQP weight optimization.
  2. CP-SAT Direct (A, H, R) Counterexample Hunter: jointly optimizes A (girth>3, M_3 1 >= 0)
     and H (maximal HHA-free) to force Phi(R) > Phi(H) or sum_v f_3(vR) >= 1 directly!
  3. Structured Adversarial Zoo (n=6..16): Obs6_sec7 glued to cycles/gadgets, blowups of Obs6_sec7,
     C_4[T_2], C_5[T_2], C_4[C_4], C_4[C_5,1,1,1], Circ_7(1,2), N_2, N_3, maximal C_3-free
     circulants, and arc-mutated perturbations with SLSQP + exact Fraction verification.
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
    rel_mul,
    set_out,
)


def rel_masks(R):
    n = len(R)
    return [sum((1 << u) for u in range(n) if R[v][u]) for v in range(n)]


def is_strongly_connected(A) -> bool:
    n = len(A)
    P = A
    for _ in range(n):
        P = rel_mul(P, A)
    return all(P[i][j] for i in range(n) for j in range(n))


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


def exact_global_min_H_cpsat(A, w_int: list[int], time_limit: float = 10.0):
    """Find EXACT global minimizer H of Phi_w(H) among all HHA-free reflexive H >= A using CP-SAT!
    Works cleanly even when n = 10..16 and #exts is huge.
    """
    n = len(A)
    A2 = rel_mul(A, A)
    model = cp_model.CpModel()
    h = {}
    for i in range(n):
        for j in range(n):
            if i == j or A[i][j]:
                h[(i, j)] = model.NewConstant(1)
            elif A[j][i] or A2[j][i]:
                # Cannot add (i,j) because H cap A^T = Delta and H^2 cap A^T = Delta (with H reflexive)
                h[(i, j)] = model.NewConstant(0)
            else:
                h[(i, j)] = model.NewBoolVar(f"h_{i}_{j}")

    # Oriented: h[i,j] + h[j,i] <= 1 for i < j
    for i in range(n):
        for j in range(i + 1, n):
            if not (A[i][j] or A[j][i]):
                model.Add(h[(i, j)] + h[(j, i)] <= 1)

    # H^2 cap A^T = Delta: for every strict arc (k -> i) in A (k != i), no j != i,k with h[i,j] and h[j,k]
    for i in range(n):
        for k in range(n):
            if i != k and A[k][i]:
                for j in range(n):
                    if j != i and j != k:
                        model.Add(h[(i, j)] + h[(j, k)] <= 1)

    # Objective: sum_v w[v] * (sum_y w[y] * b1_ind[v,y] + sum_y w[y] * b2_ind[v,y])
    # where b1_ind[v,y] = 1 iff y in (vH)A \ vH, i.e., (OR_{x: A[x][y]} h[v,x]) AND (NOT h[v,y]).
    obj_terms = []
    for v in range(n):
        for y in range(n):
            if y == v or A[v][y]:
                continue
            # Reachable in 1 step from vH: exists x with h[v,x]=1 and A[x][y]=1
            preds1 = [x for x in range(n) if A[x][y]]
            r1 = model.NewBoolVar(f"r1_{v}_{y}")
            # r1 = OR_{x in preds1} h[v,x]; since we minimize b1 = r1 AND NOT h[v,y], we only need lower bound on b1!
            # Actually r1 >= h[v,x] for all x in preds1; and b1 >= r1 - h[v,y]
            b1 = model.NewBoolVar(f"b1_{v}_{y}")
            for x in preds1:
                model.Add(b1 >= h[(v, x)] - h[(v, y)])
            preds2 = [x for x in range(n) if A2[x][y]]
            b2 = model.NewBoolVar(f"b2_{v}_{y}")
            for x in preds2:
                model.Add(b2 >= h[(v, x)] - h[(v, y)])
            coeff = w_int[v] * w_int[y]
            obj_terms.append(coeff * b1)
            obj_terms.append(coeff * b2)

    model.Minimize(sum(obj_terms))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = 4
    status = solver.Solve(model)
    if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return None, False
    H = [[int(solver.Value(h[(i, j)])) for j in range(n)] for i in range(n)]
    assert is_HHA_free(H, A)
    return H, (status == cp_model.OPTIMAL)


def evaluate_graph_deep(name: str, A, rng: random.Random, results_log: list):
    """Deeply evaluate a girth->3 digraph A:
    - Check unit weights (if M_3 >= 0 or all-set f_3 >= 0)
    - For n <= 11: check LP feasibility of all-set f_3 >= 0 and M_3 >= 0, run SLSQP!
    - For n > 11: check unit weights + M_3 LP vertices + CP-SAT exact global minimizer H!
    """
    n = len(A)
    assert is_girth_gt_3(A), f"{name} is not girth > 3!"
    A2 = rel_mul(A, A)
    A3 = rel_mul(A2, A)
    A_m = rel_masks(A)
    A2_m = rel_masks(A2)
    A3_m = rel_masks(A3)
    sc = is_strongly_connected(A)

    w1 = [Fraction(1)] * n
    m3_unit = check_singleton_M3(A, w1)
    all_f3_unit = check_all_set_f3_nonneg(A, w1)[0] if n <= 13 else None

    # Check global minimizer at unit weights if m3_unit holds!
    if m3_unit:
        if n <= 10:
            exts, _ = enumerate_HHA_extensions(A, max_exts=1200)
        else:
            exts = []
        if exts and len(exts) < 1200:
            phis = [phi_cost(H, A_m, A2_m, w1) for H in exts]
            gmin = min(phis)
            min_idxs = [i for i, p in enumerate(phis) if p == gmin]
            for idx in min_idxs:
                H = exts[idx]
                R = left_galois_residual(A, H)
                pR = phi_cost(R, A_m, A2_m, w1)
                if pR > gmin:
                    rec = {
                        "tag": "UNIT_WEIGHT_VIOL",
                        "name": name,
                        "n": n,
                        "SC": sc,
                        "all_f3_ok": all_f3_unit,
                        "m3_ok": m3_unit,
                        "phi_H": str(gmin),
                        "phi_R": str(pR),
                        "diff": str(pR - gmin),
                        "A": A,
                        "w": ["1"] * n,
                        "H": H,
                    }
                    results_log.append(rec)
                    print(f"  *** UNIT VIOLATION on {name} (n={n}, SC={sc}, all_f3={all_f3_unit}): Phi(H)={gmin} < Phi(R)={pR} (+{pR-gmin}) ***")
                    break
        else:
            H, is_opt = exact_global_min_H_cpsat(A, [1] * n, time_limit=8.0)
            if H is not None and is_opt:
                pH = phi_cost(H, A_m, A2_m, w1)
                R = left_galois_residual(A, H)
                pR = phi_cost(R, A_m, A2_m, w1)
                if pR > pH:
                    rec = {
                        "tag": "UNIT_CPSAT_GMIN_VIOL",
                        "name": name,
                        "n": n,
                        "SC": sc,
                        "all_f3_ok": all_f3_unit,
                        "m3_ok": m3_unit,
                        "phi_H": str(pH),
                        "phi_R": str(pR),
                        "diff": str(pR - pH),
                        "A": A,
                        "w": ["1"] * n,
                        "H": H,
                    }
                    results_log.append(rec)
                    print(f"  *** CPSAT-GMIN UNIT VIOLATION on {name} (n={n}, SC={sc}, all_f3={all_f3_unit}): Phi(H)={pH} < Phi(R)={pR} (+{pR-pH}) ***")

    # For n <= 10, ALSO run LP + SLSQP over BOTH all-set f_3 >= 0 AND singleton M_3 >= 0!
    if n <= 10:
        exts, _ = enumerate_HHA_extensions(A, max_exts=500)
        if not exts or len(exts) >= 500:
            return
        M3 = np.array([[3.0 * A[i][j] - 1.0 * A3[i][j] if i != j else 0.0 for j in range(n)] for i in range(n)])
        f3_rows = []
        for mask in range(1, (1 << n) - 1):
            o1 = set_out(mask, A_m, n) & ~mask
            o3 = set_out(mask, A3_m, n) & ~mask
            f3_rows.append([-(3.0 * ((o1 >> u) & 1) - 1.0 * ((o3 >> u) & 1)) for u in range(n)])
        F3_neg = np.array(f3_rows)

        def phi_mat(Rel):
            M = np.zeros((n, n), dtype=float)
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

        ext_mats = [phi_mat(H) for H in exts]
        for mode, A_ub, check_fn in [
            ("ALL_F3", F3_neg, lambda ww: check_all_set_f3_nonneg(A, ww)[0]),
            ("SINGLETON_M3", -M3, lambda ww: check_singleton_M3(A, ww)),
        ]:
            res0 = linprog(
                np.zeros(n),
                A_ub=A_ub,
                b_ub=np.zeros(len(A_ub)),
                A_eq=np.ones((1, n)),
                b_eq=np.array([float(n)]),
                bounds=[(0.01, float(n))] * n,
                method="highs",
            )
            if not res0.success:
                continue
            w_cands = [res0.x]
            for _ in range(5):
                c = np.array([rng.uniform(-1.0, 1.0) for _ in range(n)])
                r_lp = linprog(
                    c,
                    A_ub=A_ub,
                    b_ub=np.zeros(len(A_ub)),
                    A_eq=np.ones((1, n)),
                    b_eq=np.array([float(n)]),
                    bounds=[(0.01, float(n))] * n,
                    method="highs",
                )
                if r_lp.success:
                    w_cands.append(r_lp.x)
            # SLSQP on best extension
            phis0 = [float(res0.x @ M @ res0.x) for M in ext_mats]
            bidx = int(np.argmin(phis0))
            R0 = left_galois_residual(A, exts[bidx])
            Q0 = phi_mat(R0) - ext_mats[bidx]
            r_opt = minimize(
                lambda x: -float(x @ Q0 @ x),
                res0.x,
                jac=lambda x: -((Q0 + Q0.T) @ x),
                bounds=[(0.01, float(n))] * n,
                constraints=[
                    {"type": "ineq", "fun": lambda x: -(A_ub @ x)},
                    {"type": "eq", "fun": lambda x: np.sum(x) - float(n)},
                ],
                method="SLSQP",
                options={"maxiter": 60, "ftol": 1e-9},
            )
            if r_opt.success and np.all(A_ub @ r_opt.x <= 1e-6):
                w_cands.append(r_opt.x)

            for wv in w_cands:
                phis_f = [float(wv @ M @ wv) for M in ext_mats]
                gmin_f = min(phis_f)
                c_idxs = [i for i, v in enumerate(phis_f) if v <= gmin_f + 1e-5]
                if not any(float(wv @ phi_mat(left_galois_residual(A, exts[i])) @ wv) > gmin_f + 1e-5 for i in c_idxs):
                    continue
                # Rationalize
                wf = None
                for den in [24, 120, 1000, 10000]:
                    cand = [max(Fraction(1, den * 10), Fraction(float(x)).limit_denominator(den)) for x in wv]
                    if check_fn(cand):
                        wf = cand
                        break
                if wf is None:
                    continue
                exact_phis = [phi_cost(H, A_m, A2_m, wf) for H in exts]
                gmin = min(exact_phis)
                for idx, pH in enumerate(exact_phis):
                    if pH == gmin:
                        R = left_galois_residual(A, exts[idx])
                        pR = phi_cost(R, A_m, A2_m, wf)
                        if pR > gmin:
                            all_ok = check_all_set_f3_nonneg(A, wf)[0]
                            rec = {
                                "tag": f"SLSQP_{mode}_VIOL",
                                "name": name,
                                "n": n,
                                "SC": sc,
                                "all_f3_ok": all_ok,
                                "m3_ok": True,
                                "phi_H": str(gmin),
                                "phi_R": str(pR),
                                "diff": str(pR - gmin),
                                "A": A,
                                "w": [str(x) for x in wf],
                                "H": exts[idx],
                            }
                            results_log.append(rec)
                            print(
                                f"  *** {mode} VIOLATION on {name} (n={n}, SC={sc}, all_f3={all_ok}): "
                                f"Phi(H)={gmin} < Phi(R)={pR} (+{pR-gmin}) ***"
                            )
                            break


def engine_1_cpsat_twin_free(rng: random.Random, results_log: list):
    """CP-SAT generator of twin-free girth->3 digraphs with M_3 1 >= 0 on n=6..12."""
    print("=" * 78)
    print("ENGINE 1: CP-SAT TWIN-FREE NON-BLOWUP M_3 >= 0 DIGRAPHS (n = 6..12)")
    print("=" * 78)
    for n in [6, 7, 8, 9, 10, 11, 12]:
        for force_pos_sum in [False, True]:
            model = cp_model.CpModel()
            a = {}
            for i in range(n):
                for j in range(n):
                    if i == j:
                        a[(i, j)] = model.NewConstant(0)
                    else:
                        a[(i, j)] = model.NewBoolVar(f"a_{i}_{j}")

            # Oriented
            for i in range(n):
                for j in range(i + 1, n):
                    model.Add(a[(i, j)] + a[(j, i)] <= 1)

            # r2[i,j] = OR_k (a[i,k] and a[k,j]) for i != j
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
                    # Girth > 3: no 3-cycle => a[j,i] + r2[i,j] <= 1
                    model.Add(a[(j, i)] + v2 <= 1)

            # r12[i,j] = a[i,j] OR r2[i,j]
            r12 = {}
            for i in range(n):
                for j in range(n):
                    if i == j:
                        continue
                    v = model.NewBoolVar(f"r12_{i}_{j}")
                    model.AddBoolOr([a[(i, j)], r2[(i, j)]]).OnlyEnforceIf(v)
                    model.AddImplication(a[(i, j)], v)
                    model.AddImplication(r2[(i, j)], v)
                    r12[(i, j)] = v

            # r3[i,j] = r12[i,j] OR OR_k (r2[i,k] and a[k,j])
            r3 = {}
            for i in range(n):
                for j in range(n):
                    if i == j:
                        continue
                    v3 = model.NewBoolVar(f"r3_{i}_{j}")
                    cands = [r12[(i, j)]]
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

            # Min out-degree >= 1 and min in-degree >= 1 (no sinks/sources)
            for i in range(n):
                model.Add(sum(a[(i, j)] for j in range(n) if j != i) >= 1)
                model.Add(sum(a[(j, i)] for j in range(n) if j != i) >= 1)

            # M_3 1 >= 0: for all i, 3 * sum_j a[i,j] - sum_j r3[i,j] >= 0
            f3_vars = []
            for i in range(n):
                expr = 3 * sum(a[(i, j)] for j in range(n) if j != i) - sum(r3[(i, j)] for j in range(n) if j != i)
                model.Add(expr >= 0)
                f3_vars.append(expr)

            if force_pos_sum:
                model.Add(sum(f3_vars) >= 1)

            # Twin-free constraint: for every u < v, they differ in at least one outside in- or out-neighbor
            for u in range(n):
                for v in range(u + 1, n):
                    diffs = []
                    for k in range(n):
                        if k == u or k == v:
                            continue
                        d_out = model.NewBoolVar(f"do_{u}_{v}_{k}")
                        model.Add(a[(u, k)] != a[(v, k)]).OnlyEnforceIf(d_out)
                        model.Add(a[(u, k)] == a[(v, k)]).OnlyEnforceIf(d_out.Not())
                        diffs.append(d_out)
                        d_in = model.NewBoolVar(f"di_{u}_{v}_{k}")
                        model.Add(a[(k, u)] != a[(k, v)]).OnlyEnforceIf(d_in)
                        model.Add(a[(k, u)] == a[(k, v)]).OnlyEnforceIf(d_in.Not())
                        diffs.append(d_in)
                    model.AddBoolOr(diffs)

            # Symmetry breaking: vertex 0 has max out-degree (weak)
            d0 = sum(a[(0, j)] for j in range(1, n))
            for i in range(1, n):
                model.Add(d0 >= sum(a[(i, j)] for j in range(n) if j != i))

            found_count = 0
            sc_count = 0
            all_f3_count = 0
            max_sols = 12 if n <= 9 else 6
            for sol_idx in range(max_sols):
                solver = cp_model.CpSolver()
                solver.parameters.max_time_in_seconds = 6.0 if n <= 9 else 10.0
                solver.parameters.num_search_workers = 4
                status = solver.Solve(model)
                if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
                    break
                strict = [[int(solver.Value(a[(i, j)])) for j in range(n)] for i in range(n)]
                A = make_reflexive(strict)
                found_count += 1
                sc = is_strongly_connected(A)
                if sc:
                    sc_count += 1
                ok_f3 = check_all_set_f3_nonneg(A, [Fraction(1)] * n)[0] if n <= 12 else None
                if ok_f3:
                    all_f3_count += 1
                f3_vals = [int(solver.Value(e)) for e in f3_vars]
                arcs = sum(sum(r) for r in strict)
                tag = f"cpsat_tf_n{n}_{'pos' if force_pos_sum else 'any'}_{sol_idx}"
                if sol_idx < 3 or (sc and ok_f3):
                    print(f"  {tag}: arcs={arcs}, SC={sc}, all_f3_unit={ok_f3}, M3_1={f3_vals}")
                evaluate_graph_deep(tag, A, rng, results_log)

                # Add no-good cut forbidding the exact same edge set (plus slightly stronger: forbid exact subset/superset match)
                lits = []
                for i in range(n):
                    for j in range(n):
                        if i == j:
                            continue
                        if strict[i][j]:
                            lits.append(a[(i, j)].Not())
                        else:
                            lits.append(a[(i, j)])
                model.AddBoolOr(lits)
            print(f"  n={n} (pos_sum={force_pos_sum}): found={found_count}, SC={sc_count}, all_f3_unit={all_f3_count}")


def engine_2_cpsat_direct_hunter(rng: random.Random, results_log: list):
    """DIRECT CP-SAT hunter for (A, H, R) at unit weights with:
      - A girth > 3, d^+, d^- >= 1, M_3(A) 1 >= 0
      - H supseteq A, HHA-free, MAXIMAL HHA-free (cannot add any arc)
      - R = A \\ H
      - Objective: MAXIMIZE Phi_1(R) - Phi_1(H)!!
    Then for any solution with Phi_1(R) > Phi_1(H), check whether all-set f_3 >= 0 AND whether
    H (or the true global minimizer H*) violates H-Cond!
    """
    print("\n" + "=" * 78)
    print("ENGINE 2: DIRECT CP-SAT JOINT (A, H, R) HUNTER FOR Phi(R) > Phi(H) (n = 6..9)")
    print("=" * 78)
    for n in [6, 7, 8, 9]:
        model = cp_model.CpModel()
        a = {}
        h = {}
        for i in range(n):
            for j in range(n):
                if i == j:
                    a[(i, j)] = model.NewConstant(1)  # reflexive!
                    h[(i, j)] = model.NewConstant(1)  # reflexive!
                else:
                    a[(i, j)] = model.NewBoolVar(f"a_{i}_{j}")
                    h[(i, j)] = model.NewBoolVar(f"h_{i}_{j}")
                    model.AddImplication(a[(i, j)], h[(i, j)])

        # H oriented (implies A oriented)
        for i in range(n):
            for j in range(i + 1, n):
                model.Add(h[(i, j)] + h[(j, i)] <= 1)

        # H^2 cap A^T = Delta (implies A girth > 3 since A <= H!)
        for i in range(n):
            for k in range(n):
                if i != k:
                    for j in range(n):
                        if j != i and j != k:
                            model.Add(h[(i, j)] + h[(j, k)] + a[(k, i)] <= 2)

        # A^2 and A^3 (reflexive!)
        a2 = {}
        for i in range(n):
            for j in range(n):
                if i == j:
                    a2[(i, j)] = model.NewConstant(1)
                else:
                    v = model.NewBoolVar(f"a2_{i}_{j}")
                    prods = [a[(i, j)]]
                    for k in range(n):
                        if k == i or k == j:
                            continue
                        p = model.NewBoolVar(f"a2p_{i}_{k}_{j}")
                        model.AddBoolAnd([a[(i, k)], a[(k, j)]]).OnlyEnforceIf(p)
                        model.AddBoolOr([a[(i, k)].Not(), a[(k, j)].Not()]).OnlyEnforceIf(p.Not())
                        prods.append(p)
                    model.AddBoolOr(prods).OnlyEnforceIf(v)
                    for p in prods:
                        model.AddImplication(p, v)
                    a2[(i, j)] = v

        a3 = {}
        for i in range(n):
            for j in range(n):
                if i == j:
                    a3[(i, j)] = model.NewConstant(1)
                else:
                    v = model.NewBoolVar(f"a3_{i}_{j}")
                    prods = [a2[(i, j)]]
                    for k in range(n):
                        if k == i or k == j:
                            continue
                        p = model.NewBoolVar(f"a3p_{i}_{k}_{j}")
                        model.AddBoolAnd([a2[(i, k)], a[(k, j)]]).OnlyEnforceIf(p)
                        model.AddBoolOr([a2[(i, k)].Not(), a[(k, j)].Not()]).OnlyEnforceIf(p.Not())
                        prods.append(p)
                    model.AddBoolOr(prods).OnlyEnforceIf(v)
                    for p in prods:
                        model.AddImplication(p, v)
                    a3[(i, j)] = v

        # No sink / no source
        for i in range(n):
            model.Add(sum(a[(i, j)] for j in range(n) if j != i) >= 1)
            model.Add(sum(a[(j, i)] for j in range(n) if j != i) >= 1)

        # M_3(A) 1 >= 0
        for i in range(n):
            model.Add(3 * sum(a[(i, j)] for j in range(n) if j != i) - sum(a3[(i, j)] for j in range(n) if j != i) >= 0)

        # H MAXIMAL HHA-free: for every i != j, either h[i,j]=1 or h[j,i]=1 or blocked by H^2 cap A^T!
        # Adding (i,j) is blocked iff h[j,i]=1 OR (exists k: h[j,k] & a[k,i]) OR (exists k: h[k,i] & a[j,k])!
        for i in range(n):
            for j in range(n):
                if i == j:
                    continue
                blockers = [h[(i, j)], h[(j, i)]]
                for k in range(n):
                    if k == i or k == j:
                        continue
                    b1 = model.NewBoolVar(f"blk1_{i}_{j}_{k}")
                    model.AddBoolAnd([h[(j, k)], a[(k, i)]]).OnlyEnforceIf(b1)
                    model.AddBoolOr([h[(j, k)].Not(), a[(k, i)].Not()]).OnlyEnforceIf(b1.Not())
                    blockers.append(b1)
                    b2 = model.NewBoolVar(f"blk2_{i}_{j}_{k}")
                    model.AddBoolAnd([h[(k, i)], a[(j, k)]]).OnlyEnforceIf(b2)
                    model.AddBoolOr([h[(k, i)].Not(), a[(j, k)].Not()]).OnlyEnforceIf(b2.Not())
                    blockers.append(b2)
                model.AddBoolOr(blockers)

        # Left-Galois residual R = A \ H: r[v,y] = AND_u (NOT a[u,v] OR h[u,y])
        r = {}
        for v in range(n):
            for y in range(n):
                if v == y:
                    r[(v, y)] = model.NewConstant(1)
                else:
                    rv = model.NewBoolVar(f"r_{v}_{y}")
                    imps = []
                    for u in range(n):
                        imp = model.NewBoolVar(f"imp_{v}_{y}_{u}")
                        # imp = (NOT a[u,v] OR h[u,y])
                        model.AddBoolOr([a[(u, v)].Not(), h[(u, y)]]).OnlyEnforceIf(imp)
                        model.AddImplication(a[(u, v)].Not(), imp)
                        model.AddImplication(h[(u, y)], imp)
                        imps.append(imp)
                    model.AddBoolAnd(imps).OnlyEnforceIf(rv)
                    model.AddBoolOr([x.Not() for x in imps]).OnlyEnforceIf(rv.Not())
                    r[(v, y)] = rv

        # Exact Phi(H) and Phi(R)
        def build_phi_expr(rel_dict, tag):
            terms = []
            for v in range(n):
                for y in range(n):
                    if y == v:
                        continue
                    # out1[v,y] = OR_x (rel[v,x] & a[x,y])
                    o1 = model.NewBoolVar(f"{tag}_o1_{v}_{y}")
                    c1 = []
                    for x in range(n):
                        p = model.NewBoolVar(f"{tag}_p1_{v}_{x}_{y}")
                        model.AddBoolAnd([rel_dict[(v, x)], a[(x, y)]]).OnlyEnforceIf(p)
                        model.AddBoolOr([rel_dict[(v, x)].Not(), a[(x, y)].Not()]).OnlyEnforceIf(p.Not())
                        c1.append(p)
                    model.AddBoolOr(c1).OnlyEnforceIf(o1)
                    for c in c1:
                        model.AddImplication(c, o1)
                    b1 = model.NewBoolVar(f"{tag}_b1_{v}_{y}")
                    model.AddBoolAnd([o1, rel_dict[(v, y)].Not()]).OnlyEnforceIf(b1)
                    model.AddBoolOr([o1.Not(), rel_dict[(v, y)]]).OnlyEnforceIf(b1.Not())

                    o2 = model.NewBoolVar(f"{tag}_o2_{v}_{y}")
                    c2 = []
                    for x in range(n):
                        p = model.NewBoolVar(f"{tag}_p2_{v}_{x}_{y}")
                        model.AddBoolAnd([rel_dict[(v, x)], a2[(x, y)]]).OnlyEnforceIf(p)
                        model.AddBoolOr([rel_dict[(v, x)].Not(), a2[(x, y)].Not()]).OnlyEnforceIf(p.Not())
                        c2.append(p)
                    model.AddBoolOr(c2).OnlyEnforceIf(o2)
                    for c in c2:
                        model.AddImplication(c, o2)
                    b2 = model.NewBoolVar(f"{tag}_b2_{v}_{y}")
                    model.AddBoolAnd([o2, rel_dict[(v, y)].Not()]).OnlyEnforceIf(b2)
                    model.AddBoolOr([o2.Not(), rel_dict[(v, y)]]).OnlyEnforceIf(b2.Not())
                    terms.append(b1)
                    terms.append(b2)
            return sum(terms)

        phi_H_expr = build_phi_expr(h, "H")
        phi_R_expr = build_phi_expr(r, "R")
        model.Add(phi_R_expr >= phi_H_expr + 1)
        model.Maximize(phi_R_expr - phi_H_expr)

        found = 0
        for sol_idx in range(6):
            solver = cp_model.CpSolver()
            solver.parameters.max_time_in_seconds = 12.0
            solver.parameters.num_search_workers = 4
            status = solver.Solve(model)
            if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
                break
            found += 1
            A = [[int(solver.Value(a[(i, j)])) for j in range(n)] for i in range(n)]
            H = [[int(solver.Value(h[(i, j)])) for j in range(n)] for i in range(n)]
            R = left_galois_residual(A, H)
            A2_mat = rel_mul(A, A)
            A_m = rel_masks(A)
            A2_m = rel_masks(A2_mat)
            w1 = [Fraction(1)] * n
            pH = phi_cost(H, A_m, A2_m, w1)
            pR = phi_cost(R, A_m, A2_m, w1)
            ok_all_f3, worst_f3 = check_all_set_f3_nonneg(A, w1)
            sc = is_strongly_connected(A)
            # Check TRUE global minimizer of A at unit weights!
            H_opt, opt_ok = exact_global_min_H_cpsat(A, [1] * n, time_limit=5.0)
            pH_opt = phi_cost(H_opt, A_m, A2_m, w1)
            pR_opt = phi_cost(left_galois_residual(A, H_opt), A_m, A2_m, w1)
            print(
                f"  n={n} sol#{sol_idx}: SC={sc}, all_f3={ok_all_f3} (worst={worst_f3}), "
                f"maxH: Phi(H)={pH}<Phi(R)={pR} (+{pR-pH}) | GMIN: Phi(H*)={pH_opt}, Phi(R*)={pR_opt} (diff={pR_opt-pH_opt})"
            )
            if pR_opt > pH_opt:
                rec = {
                    "tag": "DIRECT_CPSAT_GMIN_VIOL",
                    "name": f"direct_n{n}_s{sol_idx}",
                    "n": n,
                    "SC": sc,
                    "all_f3_ok": ok_all_f3,
                    "m3_ok": True,
                    "phi_H": str(pH_opt),
                    "phi_R": str(pR_opt),
                    "diff": str(pR_opt - pH_opt),
                    "A": A,
                    "w": ["1"] * n,
                    "H": H_opt,
                }
                results_log.append(rec)
                print(f"  *** DIRECT CP-SAT GLOBAL-MIN VIOLATION! all_f3={ok_all_f3}, n={n}, SC={sc} ***")
            if ok_all_f3 and pR > pH:
                rec = {
                    "tag": "DIRECT_CPSAT_MAXH_ALLF3_VIOL",
                    "name": f"direct_maxH_n{n}_s{sol_idx}",
                    "n": n,
                    "SC": sc,
                    "all_f3_ok": True,
                    "m3_ok": True,
                    "phi_H": str(pH),
                    "phi_R": str(pR),
                    "gmin": str(pH_opt),
                    "diff": str(pR - pH),
                    "A": A,
                    "w": ["1"] * n,
                    "H": H,
                }
                results_log.append(rec)
                print(f"  [DIRECT CP-SAT MAX-H VIOLATION under ALL-SET f_3>=0! n={n}, SC={sc}, Phi(H)={pH}<Phi(R)={pR}, gmin={pH_opt}]")

            # Also run deep weight/SLSQP check on A!
            evaluate_graph_deep(f"direct_n{n}_s{sol_idx}", A, rng, results_log)

            # Forbid same A
            lits = []
            for i in range(n):
                for j in range(n):
                    if i == j:
                        continue
                    lits.append(a[(i, j)].Not() if A[i][j] else a[(i, j)])
            model.AddBoolOr(lits)
        print(f"  n={n}: direct CP-SAT found {found} maximal-H violations with M_3 1 >= 0.")


def lex_blowup(base_strict, fibers_strict):
    n = len(base_strict)
    offsets = []
    tot = 0
    for f in fibers_strict:
        offsets.append(tot)
        tot += len(f)
    adj = [[0] * tot for _ in range(tot)]
    for i in range(n):
        fi = fibers_strict[i]
        oi = offsets[i]
        for a in range(len(fi)):
            for b in range(len(fi)):
                if fi[a][b]:
                    adj[oi + a][oi + b] = 1
        for j in range(n):
            if base_strict[i][j]:
                oj = offsets[j]
                for a in range(len(fi)):
                    for b in range(len(fibers_strict[j])):
                        adj[oi + a][oj + b] = 1
    return adj


def engine_3_structured_zoo(rng: random.Random, results_log: list):
    """Test structured adversarial zoo: Obs6_sec7 gluings & blowups, C4/C5/Circ7/N2/N3 blowups,
    maximal C_3-free circulants, and arc-mutated perturbations!"""
    print("\n" + "=" * 78)
    print("ENGINE 3: STRUCTURED ADVERSARIAL ZOO (Obs6 GLUINGS, BLOWUPS, CIRCULANTS, n=6..16)")
    print("=" * 78)
    c4 = circulant(4, [1])
    c5 = circulant(5, [1])
    c7 = circulant(7, [1, 2])
    n2 = circulant(8, [1, 3])
    n3_11 = circulant(11, [1, 3, 4])
    n3_13 = circulant(13, [1, 3, 4])
    n3_14 = circulant(14, [1, 3, 4, 6])
    t1 = [[0]]
    t2 = [[0, 1], [0, 0]]
    t3 = [[0, 1, 1], [0, 0, 1], [0, 0, 0]]
    rows6 = [[0, 1, 2], [1, 2, 3], [2, 3, 4], [3, 4], [4, 5], [0, 1, 5]]
    obs6_strict = [[1 if (j != i and j in rows6[i]) else 0 for j in range(6)] for i in range(6)]

    zoo = [
        ("Obs6_sec7", obs6_strict),
        ("C4[T2,T2,T2,T2]", lex_blowup(c4, [t2, t2, t2, t2])),
        ("C5[T2,T2,T2,T2,T2]", lex_blowup(c5, [t2, t2, t2, t2, t2])),
        ("C5[T2,1,1,1,1]", lex_blowup(c5, [t2, t1, t1, t1, t1])),
        ("C5[T2,T2,1,1,1]", lex_blowup(c5, [t2, t2, t1, t1, t1])),
        ("C4[C4,1,1,1]", lex_blowup(c4, [c4, t1, t1, t1])),
        ("C4[C5,1,1,1]", lex_blowup(c4, [c5, t1, t1, t1])),
        ("C5[C4,1,1,1,1]", lex_blowup(c5, [c4, t1, t1, t1, t1])),
        ("C4[C4,C4,C4,C4]", lex_blowup(c4, [c4, c4, c4, c4])),
        ("C4[Obs6,1,1,1]", lex_blowup(c4, [obs6_strict, t1, t1, t1])),
        ("C5[Obs6,1,1,1,1]", lex_blowup(c5, [obs6_strict, t1, t1, t1, t1])),
        ("Obs6[T2,1,1,1,1,1]", lex_blowup(obs6_strict, [t2, t1, t1, t1, t1, t1])),
        ("Obs6[1,1,1,T2,1,1]", lex_blowup(obs6_strict, [t1, t1, t1, t2, t1, t1])),
        ("Obs6[T2,1,T2,1,1,1]", lex_blowup(obs6_strict, [t2, t1, t2, t1, t1, t1])),
        ("Obs6[1,1,1,1,T2,T2]", lex_blowup(obs6_strict, [t1, t1, t1, t1, t2, t2])),
        ("Circ7(1,2)", c7),
        ("Circ7[T2,1..]", lex_blowup(c7, [t2] + [t1] * 6)),
        ("Circ7[T2,T2,1..]", lex_blowup(c7, [t2, t2] + [t1] * 5)),
        ("N2=Circ8(1,3)", n2),
        ("N3_11=Circ11(1,3,4)", n3_11),
        ("N3_13=Circ13(1,3,4)", n3_13),
        ("N3_14=Circ14(1,3,4,6)", n3_14),
    ]

    # Gluing Obs6_sec7 to cycles & gadgets:
    # 1. Obs6 + extra vertex 6 forming a 4-cycle or 5-cycle through vertex 3->4->5->0 (e.g., 2->6->5, 3->6->0, etc.)
    for label, extra_edges in [
        ("Obs6+v6_360_61", [(3, 6), (6, 0), (6, 1)]),
        ("Obs6+v6_265_365", [(2, 6), (3, 6), (6, 5)]),
        ("Obs6+v6_4601_36", [(4, 6), (6, 0), (6, 1), (3, 6)]),
        ("Obs6+v6_562_06", [(5, 6), (6, 2), (0, 6)]),
        ("Obs6+v6v7_bridge", [(3, 6), (6, 7), (7, 0), (7, 1), (4, 7), (2, 6)]),
        ("Obs6+v6v7_alt", [(2, 6), (3, 6), (6, 7), (7, 5), (4, 7), (7, 0)]),
    ]:
        nn = 1 + max(max(u, v) for u, v in extra_edges)
        g = [[0] * nn for _ in range(nn)]
        for i in range(6):
            for j in range(6):
                g[i][j] = obs6_strict[i][j]
        for u, v in extra_edges:
            g[u][v] = 1
        if is_girth_gt_3(make_reflexive(g)):
            zoo.append((label, g))

    # 2. Random C3-free extensions of Obs6 + 1..3 extra vertices!
    for extra_v in [1, 2, 3]:
        nn = 6 + extra_v
        for idx in range(25):
            g = [[0] * nn for _ in range(nn)]
            for i in range(6):
                for j in range(6):
                    g[i][j] = obs6_strict[i][j]
            pairs = [(u, v) for u in range(nn) for v in range(nn) if u != v and (u >= 6 or v >= 6)]
            rng.shuffle(pairs)
            for u, v in pairs:
                if g[v][u]:
                    continue
                if any(g[v][w] and g[w][u] for w in range(nn)):
                    continue
                if rng.random() < 0.85:
                    g[u][v] = 1
            if is_girth_gt_3(make_reflexive(g)):
                zoo.append((f"Obs6+ext{extra_v}_{idx}", g))

    # 3. Single/double arc deletions from C4[T2,T2,1,1] and C5[T2,T2,1,1,1] and Circ7[T2,1..]
    for base_name, base_g in [
        ("C4[T2,T2,1,1]", lex_blowup(c4, [t2, t2, t1, t1])),
        ("C4[T2,T2,T2,1]", lex_blowup(c4, [t2, t2, t2, t1])),
        ("C5[T2,T2,1,1,1]", lex_blowup(c5, [t2, t2, t1, t1, t1])),
        ("Circ7[T2,1..]", lex_blowup(c7, [t2] + [t1] * 6)),
    ]:
        nn = len(base_g)
        arcs = [(u, v) for u in range(nn) for v in range(nn) if base_g[u][v]]
        for idx in range(15):
            g = [row[:] for row in base_g]
            k_del = rng.choice([1, 2, 3])
            for u, v in rng.sample(arcs, min(k_del, len(arcs))):
                g[u][v] = 0
            # Optionally add a valid C3-free arc
            cands = [(u, v) for u in range(nn) for v in range(nn) if u != v and not g[u][v] and not g[v][u] and not any(g[v][w] and g[w][u] for w in range(nn))]
            if cands and rng.random() < 0.5:
                u, v = rng.choice(cands)
                g[u][v] = 1
            if is_girth_gt_3(make_reflexive(g)):
                zoo.append((f"{base_name}_mut{idx}", g))

    # 4. Maximal C_3-free circulants on n=6..14
    for nn in range(6, 15):
        seen_steps = set()
        for _ in range(30):
            cands = list(range(1, nn))
            rng.shuffle(cands)
            steps = []
            for s in cands:
                if (nn - s) % nn in steps:
                    continue
                ok = True
                for a_s in steps + [s]:
                    for b_s in steps + [s]:
                        if (a_s + b_s) % nn == (nn - s) % nn or (a_s + s) % nn == (nn - b_s) % nn:
                            ok = False
                            break
                    if not ok:
                        break
                if ok:
                    steps.append(s)
            key = tuple(sorted(steps))
            if key not in seen_steps and key:
                g = circulant(nn, list(key))
                if is_girth_gt_3(make_reflexive(g)):
                    seen_steps.add(key)
                    zoo.append((f"Circ_{nn}_{list(key)}", g))

    print(f"  Evaluating {len(zoo)} structured adversarial graphs (filtering girth > 3)...")
    valid_zoo = 0
    for gname, strict in zoo:
        A = make_reflexive(strict)
        if not is_girth_gt_3(A):
            continue
        valid_zoo += 1
        evaluate_graph_deep(gname, A, rng, results_log)
    print(f"  Structured zoo complete ({valid_zoo} girth>3 graphs). Total violations logged: {len(results_log)}")


def main():
    t0 = time.time()
    rng = random.Random(20270111)
    results_log = []
    if "--only3" in sys.argv:
        engine_3_structured_zoo(rng, results_log)
    else:
        if "--skip1" not in sys.argv:
            engine_1_cpsat_twin_free(rng, results_log)
        engine_2_cpsat_direct_hunter(rng, results_log)
        engine_3_structured_zoo(rng, results_log)

    out_path = Path(__file__).resolve().parent / "m3_red_attack2_results.json"
    out_path.write_text(json.dumps(results_log, indent=2))
    print(f"\nM3-RED Attack 2 finished in {time.time() - t0:.1f}s. Total logged events: {len(results_log)}")


if __name__ == "__main__":
    main()
