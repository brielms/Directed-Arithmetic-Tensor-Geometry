#!/usr/bin/env python3
"""M3-RED Attack 5: Four Surgical Deep Probes!
  Probe 1: CP-SAT hunt for STRONGLY CONNECTED girth->3 digraphs (n=7..11) satisfying singleton
           M_3 1 >= 0 while FAILING all-set f_3(X) >= 0 (specifically some |X|=2 or |X|=3 has f_3(X) < 0),
           and test whether they break H-Cond under singleton M_3!
  Probe 2: CP-SAT hunt for STRONGLY CONNECTED girth->3 digraphs (n=7..12) with M_3 1 >= 0 AND some
           vertex v having f_3({v}) = 0 and d^{++}(v) != d^+(v) (i.e. b_2({v}) != 2 b_1({v})) —
           the exact trigger to break 1-parameter p_gamma (gamma != 1) AND test H-Cond!
  Probe 3: Test MAXIMAL HHA-free & ROWWISE-SATURATED H on STRONGLY CONNECTED all-set f_3 >= 0 graphs
           (C_5, C_6, C_7, Circ_8(1,2), Circ_9(1,2), Circ_11(1,2,3), C_4[C_5,1,1,1], C_5[T_2,1..],
           and CP-SAT direct hunt for SC + all-set f_3 >= 0 + maximal H violating Phi(R) <= Phi(H))!
  Probe 4: Check weighted M_3 w >= 0 polytope on Circ_8(1,2), Circ_9(1,2), Circ_11(1,2,3), C_4[C_5,1,1,1],
           and the 12v twin-free graphs from Attack 3 (does any non-unit w > 0 in all-set f_3 >= 0
           have b_2(vR) != 2 b_1(vR) or break H-Cond or p_gamma?!).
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
from m3_red_attack2_cpsat import exact_global_min_H_cpsat, lex_blowup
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


def is_sc(A) -> bool:
    n = len(A)
    P = A
    for _ in range(n):
        P = rel_mul(P, A)
    return all(P[i][j] for i in range(n) for j in range(n))


def is_maximal_HHA(H, A) -> bool:
    n = len(A)
    for u in range(n):
        for v in range(n):
            if u != v and not H[u][v] and not H[v][u]:
                H[u][v] = 1
                ok = is_HHA_free(H, A)
                H[u][v] = 0
                if ok:
                    return False
    return True


def build_base_sc_m3_model(n: int):
    """Build CP-SAT model for a strongly connected girth->3 digraph with M_3 1 >= 0."""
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
            ps = []
            for k in range(n):
                if k == i or k == j:
                    continue
                p = model.NewBoolVar(f"p2_{i}_{k}_{j}")
                model.AddBoolAnd([a[(i, k)], a[(k, j)]]).OnlyEnforceIf(p)
                model.AddBoolOr([a[(i, k)].Not(), a[(k, j)].Not()]).OnlyEnforceIf(p.Not())
                ps.append(p)
            model.AddBoolOr(ps).OnlyEnforceIf(v2)
            for p in ps:
                model.AddImplication(p, v2)
            r2[(i, j)] = v2
            model.Add(a[(j, i)] + v2 <= 1)

    # r12[i,j] = a[i,j] OR r2[i,j] (distance 1 or 2)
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

    r3 = {}
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            v3 = model.NewBoolVar(f"r3_{i}_{j}")
            cs = [r12[(i, j)]]
            for k in range(n):
                if k == i or k == j:
                    continue
                p = model.NewBoolVar(f"p3_{i}_{k}_{j}")
                model.AddBoolAnd([r2[(i, k)], a[(k, j)]]).OnlyEnforceIf(p)
                model.AddBoolOr([r2[(i, k)].Not(), a[(k, j)].Not()]).OnlyEnforceIf(p.Not())
                cs.append(p)
            model.AddBoolOr(cs).OnlyEnforceIf(v3)
            for c in cs:
                model.AddImplication(c, v3)
            r3[(i, j)] = v3

    # Strong connectivity via out- and in-arborescences rooted at 0
    d_out = [model.NewIntVar(0 if i == 0 else 1, 0 if i == 0 else n - 1, f"do_{i}") for i in range(n)]
    d_in = [model.NewIntVar(0 if i == 0 else 1, 0 if i == 0 else n - 1, f"di_{i}") for i in range(n)]
    for v in range(1, n):
        po, pi = [], []
        for u in range(n):
            if u == v:
                continue
            fo = model.NewBoolVar(f"po_{u}_{v}")
            model.AddImplication(fo, a[(u, v)])
            model.Add(d_out[v] >= d_out[u] + 1).OnlyEnforceIf(fo)
            po.append(fo)
            fi = model.NewBoolVar(f"pi_{v}_{u}")
            model.AddImplication(fi, a[(v, u)])
            model.Add(d_in[v] >= d_in[u] + 1).OnlyEnforceIf(fi)
            pi.append(fi)
        model.Add(sum(po) == 1)
        model.Add(sum(pi) == 1)

    # M_3 1 >= 0
    f3_exprs = []
    for i in range(n):
        e = 3 * sum(a[(i, j)] for j in range(n) if j != i) - sum(r3[(i, j)] for j in range(n) if j != i)
        model.Add(e >= 0)
        f3_exprs.append(e)

    return model, a, r2, r12, r3, f3_exprs


def probe_1_sc_m3_not_all_f3():
    """Can a STRONGLY CONNECTED girth->3 digraph satisfy M_3 1 >= 0 while failing f_3({0,1}) >= 0 or f_3({0,1,2}) >= 0?"""
    print("=" * 78)
    print("PROBE 1: SC GIRTH->3 WITH M_3 1 >= 0 BUT SOME SUBSET f_3(X) < 0 (n = 7..11)")
    print("=" * 78)
    found = []
    for n in [7, 8, 9, 10, 11]:
        for k_sub in [2, 3]:
            model, a, r2, r12, r3, f3_exprs = build_base_sc_m3_model(n)
            # Without loss of generality, let X = {0, ..., k_sub - 1} violate f_3(X) <= -1!
            X = list(range(k_sub))
            comp = list(range(k_sub, n))
            o1_vars, o3_vars = [], []
            for y in comp:
                u1 = model.NewBoolVar(f"xo1_{y}")
                l1 = [a[(x, y)] for x in X]
                model.AddBoolOr(l1).OnlyEnforceIf(u1)
                for lv in l1:
                    model.AddImplication(lv, u1)
                o1_vars.append(u1)

                u3 = model.NewBoolVar(f"xo3_{y}")
                l3 = [r3[(x, y)] for x in X]
                model.AddBoolOr(l3).OnlyEnforceIf(u3)
                for lv in l3:
                    model.AddImplication(lv, u3)
                o3_vars.append(u3)
            model.Add(3 * sum(o1_vars) - sum(o3_vars) <= -1)

            solver = cp_model.CpSolver()
            solver.parameters.max_time_in_seconds = 12.0
            solver.parameters.num_search_workers = 4
            st = solver.Solve(model)
            st_name = {cp_model.OPTIMAL: "OPT", cp_model.FEASIBLE: "FEAS", cp_model.INFEASIBLE: "UNSAT", cp_model.UNKNOWN: "TIMEOUT"}[st]
            if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
                strict = [[int(solver.Value(a[(i, j)])) for j in range(n)] for i in range(n)]
                A = make_reflexive(strict)
                assert is_sc(A) and is_girth_gt_3(A)
                A_m = rel_masks(A)
                A2_m = rel_masks(rel_mul(A, A))
                w1 = [Fraction(1)] * n
                H_opt, opt_ok = exact_global_min_H_cpsat(A, [1] * n, time_limit=8.0)
                pH = phi_cost(H_opt, A_m, A2_m, w1)
                R = left_galois_residual(A, H_opt)
                pR = phi_cost(R, A_m, A2_m, w1)
                ok_f3, worst = check_all_set_f3_nonneg(A, w1)
                f3v = [int(solver.Value(e)) for e in f3_exprs]
                print(f"  *** FOUND SC M3>=0 & f3(X)<0! n={n} |X|={k_sub}: arcs={sum(sum(r) for r in strict)}, M3_1={f3v}, worst_f3={worst}, GMIN(opt={opt_ok}): Phi(H)={pH}, Phi(R)={pR} (diff={pR-pH}) ***")
                found.append({"n": n, "k_sub": k_sub, "A": A, "H_opt": H_opt, "pH": str(pH), "pR": str(pR), "M3_1": f3v, "worst": (bin(worst[0]), str(worst[1]))})
            else:
                print(f"  n={n:2d} |X|={k_sub}: {st_name}")
    return found


def probe_2_sc_b2_ne_2b1():
    """Can a STRONGLY CONNECTED girth->3 digraph satisfy M_3 1 >= 0 AND have vertex 0 with f_3({0}) = 0 and b_2({0}) != 2 b_1({0})?"""
    print("\n" + "=" * 78)
    print("PROBE 2: SC GIRTH->3 WITH M_3 1 >= 0 AND f_3({0})=0, b_2({0}) != 2 b_1({0}) (n = 7..12)")
    print("=" * 78)
    found = []
    for n in [7, 8, 9, 10, 11, 12]:
        for sign in ["lt", "gt"]:
            model, a, r2, r12, r3, f3_exprs = build_base_sc_m3_model(n)
            # f_3({0}) = 0
            model.Add(f3_exprs[0] == 0)
            b1_0 = sum(a[(0, j)] for j in range(1, n))
            b2_0 = sum(r12[(0, j)] for j in range(1, n))
            if sign == "lt":
                model.Add(b2_0 <= 2 * b1_0 - 1)
            else:
                model.Add(b2_0 >= 2 * b1_0 + 1)

            solver = cp_model.CpSolver()
            solver.parameters.max_time_in_seconds = 12.0
            solver.parameters.num_search_workers = 4
            st = solver.Solve(model)
            st_name = {cp_model.OPTIMAL: "OPT", cp_model.FEASIBLE: "FEAS", cp_model.INFEASIBLE: "UNSAT", cp_model.UNKNOWN: "TIMEOUT"}[st]
            if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
                strict = [[int(solver.Value(a[(i, j)])) for j in range(n)] for i in range(n)]
                A = make_reflexive(strict)
                assert is_sc(A) and is_girth_gt_3(A)
                w1 = [Fraction(1)] * n
                ok_f3, worst = check_all_set_f3_nonneg(A, w1)
                A2 = rel_mul(A, A)
                A_m = rel_masks(A)
                A2_m = rel_masks(A2)
                b1v = int(b_j_cost(1, A_m, w1, n))
                b2v = int(b_j_cost(1, A2_m, w1, n))
                print(f"  *** FOUND SC f_3(0)=0 & b2!=2b1 ({sign})! n={n}: arcs={sum(sum(r) for r in strict)}, b1(0)={b1v}, b2(0)={b2v}, all_f3={ok_f3} (worst={worst}) ***")
                # Check H-Cond and p_gamma!
                exts, _ = enumerate_HHA_extensions(A, max_exts=1500)
                if len(exts) < 1500:
                    for gam in [Fraction(1, 2), Fraction(1, 1), Fraction(2, 1)]:
                        phis = [phi_cost(H, A_m, A2_m, w1, gam) for H in exts]
                        gm = min(phis)
                        midxs = [i for i, p in enumerate(phis) if p == gm]
                        diffs = [phi_cost(left_galois_residual(A, exts[i]), A_m, A2_m, w1, gam) - gm for i in midxs]
                        print(f"    gamma={gam}: gmin={gm}, #mins={len(midxs)}, R-H in [{min(diffs)}, {max(diffs)}]")
                else:
                    H_opt, opt_ok = exact_global_min_H_cpsat(A, [1] * n, time_limit=8.0)
                    pH = phi_cost(H_opt, A_m, A2_m, w1)
                    pR = phi_cost(left_galois_residual(A, H_opt), A_m, A2_m, w1)
                    print(f"    CPSAT GMIN(opt={opt_ok}): Phi(H)={pH}, Phi(R)={pR}, diff={pR-pH}")
                found.append({"n": n, "sign": sign, "all_f3": ok_f3, "A": A})
            else:
                print(f"  n={n:2d} ({sign}): {st_name}")
    return found


def probe_3_sc_maximal_H_and_gamma():
    """Check MAXIMAL HHA-free H on strongly connected all-set f_3 >= 0 graphs AND check C_5/C_6/C_7/Circ8(1,2)/C4[C5,1,1,1]!"""
    print("\n" + "=" * 78)
    print("PROBE 3: MAXIMAL HHA-FREE H ON STRONGLY CONNECTED ALL-SET f_3 >= 0 GRAPHS")
    print("=" * 78)
    c4 = circulant(4, [1])
    c5 = circulant(5, [1])
    t1 = [[0]]
    t2 = [[0, 1], [0, 0]]
    candidates = [
        ("C5", make_reflexive(c5), [Fraction(1)] * 5),
        ("C6", make_reflexive(circulant(6, [1])), [Fraction(1)] * 6),
        ("Circ8(1,2)", make_reflexive(circulant(8, [1, 2])), [Fraction(1)] * 8),
        ("Circ11(1,2,3)", make_reflexive(circulant(11, [1, 2, 3])), [Fraction(1)] * 11),
        ("C5[T2,1,1,1,1]", make_reflexive(lex_blowup(c5, [t2, t1, t1, t1, t1])), [Fraction(1, 2), Fraction(1, 2), Fraction(1), Fraction(1), Fraction(1), Fraction(1)]),
        ("C4[C5,1,1,1]", make_reflexive(lex_blowup(c4, [c5, t1, t1, t1])), [Fraction(1, 5)] * 5 + [Fraction(1)] * 3),
        ("C5[C4,1,1,1,1]", make_reflexive(lex_blowup(c5, [c4, t1, t1, t1, t1])), [Fraction(1, 4)] * 4 + [Fraction(1)] * 4),
    ]
    sc_max_viols = []
    for name, A, w in candidates:
        n = len(A)
        ok_f3, worst = check_all_set_f3_nonneg(A, w)
        A2 = rel_mul(A, A)
        A_m = rel_masks(A)
        A2_m = rel_masks(A2)
        exts, vm = enumerate_HHA_extensions(A, max_exts=3000)
        if len(exts) >= 3000:
            print(f"  {name}: all_f3={ok_f3}, #exts>=3000 (skipped full enum)")
            continue
        phis = [phi_cost(H, A_m, A2_m, w) for H in exts]
        gmin = min(phis)
        n_max = 0
        n_max_viol = 0
        n_gmin_viol = 0
        sample_viol = None
        for idx, H in enumerate(exts):
            pH = phis[idx]
            R = left_galois_residual(A, H)
            pR = phi_cost(R, A_m, A2_m, w)
            if pH == gmin and pR > pH:
                n_gmin_viol += 1
            if is_maximal_HHA(H, A):
                n_max += 1
                if pR > pH:
                    n_max_viol += 1
                    if sample_viol is None:
                        pRA = phi_cost(rel_mul(R, A), A_m, A2_m, w)
                        sample_viol = (str(pH), str(pRA), str(pR), str(gmin), H)
        print(f"  {name:16s}: SC={is_sc(A)}, all_f3={ok_f3}, #exts={len(exts):4d}, #maxH={n_max:3d}, maxH_viol={n_max_viol:3d}, gmin_viol={n_gmin_viol}")
        if sample_viol is not None:
            print(f"    *** SC MAXIMAL-H VIOLATION under ALL-SET f_3>=0! Phi(H)={sample_viol[0]}, Phi(RA)={sample_viol[1]}, Phi(R)={sample_viol[2]} (gmin={sample_viol[3]}) ***")
            sc_max_viols.append({"name": name, "n": n, "w": [str(x) for x in w], "A": A, "H": sample_viol[4], "pH": sample_viol[0], "pRA": sample_viol[1], "pR": sample_viol[2], "gmin": sample_viol[3]})

    # Also test gamma in {1/4, 1/2, 2, 5} on ALL of them!
    print("  Testing 1-parameter p_gamma on these SC all-set f_3 >= 0 graphs:")
    for name, A, w in candidates:
        n = len(A)
        A2 = rel_mul(A, A)
        A_m = rel_masks(A)
        A2_m = rel_masks(A2)
        exts, _ = enumerate_HHA_extensions(A, max_exts=3000)
        if len(exts) >= 3000:
            continue
        for gam in [Fraction(1, 4), Fraction(1, 2), Fraction(2, 1), Fraction(5, 1)]:
            phis = [phi_cost(H, A_m, A2_m, w, gam) for H in exts]
            gm = min(phis)
            diffs = [phi_cost(left_galois_residual(A, exts[i]), A_m, A2_m, w, gam) - gm for i, p in enumerate(phis) if p == gm]
            if max(diffs) > 0:
                print(f"    *** GAMMA VIOLATION! {name} gamma={gam}: gmin={gm}, max_diff=+{max(diffs)} ***")
    return sc_max_viols


def main():
    t0 = time.time()
    p1 = probe_1_sc_m3_not_all_f3()
    p2 = probe_2_sc_b2_ne_2b1()
    p3 = probe_3_sc_maximal_H_and_gamma()
    out = {"probe1_sc_m3_not_f3": p1, "probe2_sc_b2_ne_2b1": p2, "probe3_sc_maxH_viols": p3}
    (Path(__file__).resolve().parent / "m3_red_attack5_results.json").write_text(json.dumps(out, indent=2))
    print(f"\nM3-RED Attack 5 finished in {time.time() - t0:.1f}s.")


if __name__ == "__main__":
    main()
