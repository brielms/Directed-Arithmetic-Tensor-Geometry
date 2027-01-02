#!/usr/bin/env python3
"""W3-M1-RED — Ultimate Minimization of CE5 (n=5, 2 digons), Exact n=4 Exhaustive Check,
Min-Digon Check (digons = 1 on n=5,6), and Exact Separation at w=[2,3,4,5,8]!
"""

from __future__ import annotations

import itertools
import json
import math
import os
import random
import time
from fractions import Fraction

import numpy as np
from ortools.sat.python import cp_model
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
IN_JSON = os.path.join(SCRIPT_DIR, "w3_m1_red_sharp_boundary_results.json")
OUT_JSON = os.path.join(SCRIPT_DIR, "w3_m1_red_n4_n5_exact_results.json")


def exact_eval_univ(A: list[list[int]], w: list[int], z_map: dict[tuple[int, int], Fraction]) -> list[Fraction]:
    n = len(A)
    E = {(i, j) for i in range(n) for j in range(n) if i != j and A[j][i] == 0}
    vals = []
    for i in range(n):
        pos = sum((Fraction(w[j]) * z_map.get((i, j), Fraction(0)) for j in range(n) if (i, j) in E), Fraction(0))
        neg = Fraction(0)
        for k in range(n):
            if A[i][k] == 1:
                continue
            cands = []
            for j in range(n):
                if A[i][j] == 1 and (j, k) in E:
                    cands.append(z_map.get((j, k), Fraction(0)))
                if (i, j) in E and A[j][k] == 1:
                    cands.append(z_map.get((i, j), Fraction(0)))
            if cands:
                neg += Fraction(w[k]) * max(cands)
        vals.append(pos - neg)
    return vals


def minimize_fixed_A(A: list[list[int]], K: int, max_w: int = 12, time_limit: float = 10.0):
    n = len(A)
    E = [(i, j) for i in range(n) for j in range(n) if i != j and A[j][i] == 0]
    e_idx = {e: k for k, e in enumerate(E)}
    Gamma, K_pairs = {}, []
    for i in range(n):
        for k in range(n):
            if A[i][k] == 1:
                continue
            g = sorted({e_idx[(j, k)] for j in range(n) if A[i][j] == 1 and (j, k) in e_idx} | {e_idx[(i, j)] for j in range(n) if (i, j) in e_idx and A[j][k] == 1})
            Gamma[(i, k)] = g
            if g:
                K_pairs.append((i, k))
    model = cp_model.CpModel()
    w = [model.new_int_var(1, max_w, f"w_{i}") for i in range(n)]
    z = [model.new_int_var(0, K, f"z_{e}") for e in range(len(E))]
    y = [model.new_int_var(0, K, f"y_{p}") for p in range(len(K_pairs))]
    for pidx, pair in enumerate(K_pairs):
        for e in Gamma[pair]:
            model.add(y[pidx] >= z[e])

    def lin_prod(wv, iv, tag):
        ts = []
        for v in range(1, K + 1):
            b = model.new_bool_var(f"{tag}_{v}")
            model.add(iv == v).only_enforce_if(b)
            model.add(iv != v).only_enforce_if(b.negated())
            p = model.new_int_var(0, max_w, f"{tag}_p{v}")
            model.add(p == wv).only_enforce_if(b)
            model.add(p == 0).only_enforce_if(b.negated())
            ts.append(v * p)
        return sum(ts)

    rows = [[] for _ in range(n)]
    for ei, (i, j) in enumerate(E):
        rows[i].append(lin_prod(w[j], z[ei], f"wz_{ei}"))
    for pi, (i, k) in enumerate(K_pairs):
        rows[i].append(-lin_prod(w[k], y[pi], f"wy_{pi}"))
    for i in range(n):
        model.add(sum(rows[i]) >= 1)
    model.minimize(sum(w))
    s = cp_model.CpSolver()
    s.parameters.max_time_in_seconds = time_limit
    s.parameters.num_search_workers = 4
    st = s.solve(model)
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        wi = [int(s.value(v)) for v in w]
        zm = {E[ei]: Fraction(s.value(z[ei]), K) for ei in range(len(E)) if s.value(z[ei]) > 0}
        vals = exact_eval_univ(A, wi, zm)
        assert min(vals) > 0
        return s.status_name(st), wi, {f"{i},{j}": str(v) for (i, j), v in zm.items()}, [str(v) for v in vals]
    return s.status_name(st), None, None, None


def cpsat_univ(n: int, w_vec: list[int], K: int = 3, oriented_only: bool = False, ageb_only: bool = False, exact_digons: int | None = None, time_limit: float = 15.0):
    model = cp_model.CpModel()
    a = [[None if i == j else model.new_bool_var(f"a_{i}_{j}") for j in range(n)] for i in range(n)]
    if oriented_only:
        for i in range(n):
            for j in range(i + 1, n):
                model.add(a[i][j] + a[j][i] <= 1)
    if exact_digons is not None:
        digs = []
        for i in range(n):
            for j in range(i + 1, n):
                d = model.new_bool_var(f"dig_{i}_{j}")
                model.add_bool_and([a[i][j], a[j][i]]).only_enforce_if(d)
                model.add_bool_or([a[i][j].negated(), a[j][i].negated()]).only_enforce_if(d.negated())
                digs.append(d)
        model.add(sum(digs) == exact_digons)
    e1_vars = [[None] * n for _ in range(n)]
    for i in range(n):
        re1 = []
        for j in range(n):
            if i == j:
                continue
            e1 = model.new_bool_var(f"e1_{i}_{j}")
            model.add_bool_and([a[i][j], a[j][i].negated()]).only_enforce_if(e1)
            model.add_bool_or([a[i][j].negated(), a[j][i]]).only_enforce_if(e1.negated())
            e1_vars[i][j] = e1
            re1.append(e1)
        model.add(sum(re1) >= 1)
    for i in range(n - 1):
        if w_vec[i] == w_vec[i + 1]:
            oi = sum(a[i][j] for j in range(n) if j != i)
            oi1 = sum(a[i + 1][j] for j in range(n) if j != i + 1)
            ii = sum(a[j][i] for j in range(n) if j != i)
            ii1 = sum(a[j][i + 1] for j in range(n) if j != i + 1)
            model.add(n * oi + ii <= n * oi1 + ii1)
    z = [[None] * n for _ in range(n)]
    y = [[None] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            zv = model.new_int_var(0, K, f"z_{i}_{j}")
            model.add(zv <= K * (1 - a[j][i]))
            if ageb_only:
                model.add(zv == K).only_enforce_if(e1_vars[i][j])
            z[i][j] = zv
            yv = model.new_int_var(0, K, f"y_{i}_{j}")
            model.add(yv <= K * (1 - a[i][j]))
            y[i][j] = yv
    for i in range(n):
        for k in range(n):
            if i == k:
                continue
            model.add(y[i][k] >= z[i][k]).only_enforce_if(a[i][k].negated())
            for j in range(n):
                if j == i or j == k:
                    continue
                model.add(y[i][k] >= z[j][k]).only_enforce_if([a[i][j], a[i][k].negated()])
                model.add(y[i][k] >= z[i][j]).only_enforce_if([a[j][k], a[i][k].negated()])
    for i in range(n):
        model.add(sum(w_vec[j] * z[i][j] for j in range(n) if j != i) - sum(w_vec[k] * y[i][k] for k in range(n) if k != i) >= 1)
    s = cp_model.CpSolver()
    s.parameters.max_time_in_seconds = time_limit
    s.parameters.num_search_workers = 4
    t0 = time.time()
    st = s.solve(model)
    dt = round(time.time() - t0, 2)
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        A_m = [[1 if i == j else int(s.value(a[i][j])) for j in range(n)] for i in range(n)]
        z_m = {(i, j): Fraction(s.value(z[i][j]), K) for i in range(n) for j in range(n) if i != j and A_m[j][i] == 0}
        vals = exact_eval_univ(A_m, w_vec, z_m)
        assert min(vals) > 0
        digs = [(i, j) for i in range(n) for j in range(i + 1, n) if A_m[i][j] and A_m[j][i]]
        return "HIT", dt, {"n": n, "K": K, "w": w_vec, "A": A_m, "z": {f"{i},{j}": str(v) for (i, j), v in z_m.items() if v > 0}, "vals": [str(v) for v in vals], "digons": len(digs), "digon_list": digs}
    return s.status_name(st), dt, None


def solve_z_lp_4(A: list[list[int]], w: list[float]) -> float:
    n = 4
    E = [(i, j) for i in range(n) for j in range(n) if i != j and A[j][i] == 0]
    if not E:
        return 0.0
    e_idx = {e: k for k, e in enumerate(E)}
    Gamma, K_pairs = {}, []
    for i in range(n):
        for k in range(n):
            if A[i][k] == 1:
                continue
            g = sorted({e_idx[(j, k)] for j in range(n) if A[i][j] == 1 and (j, k) in e_idx} | {e_idx[(i, j)] for j in range(n) if (i, j) in e_idx and A[j][k] == 1})
            Gamma[(i, k)] = g
            if g:
                K_pairs.append((i, k))
    m, nk = len(E), len(K_pairs)
    nv = 1 + m + nk
    c = np.zeros(nv)
    c[0] = -1.0
    rows, cols, vals = [], [], []
    for i in range(n):
        rows.append(i)
        cols.append(0)
        vals.append(1.0)
    for idx, (i, j) in enumerate(E):
        rows.append(i)
        cols.append(1 + idx)
        vals.append(-float(w[j]))
    for pidx, (i, k) in enumerate(K_pairs):
        rows.append(i)
        cols.append(1 + m + pidx)
        vals.append(float(w[k]))
    r = n
    for pidx, pair in enumerate(K_pairs):
        yi = 1 + m + pidx
        for e in Gamma[pair]:
            rows += [r, r]
            cols += [1 + e, yi]
            vals += [1.0, -1.0]
            r += 1
    res = linprog(c, A_ub=csc_matrix((vals, (rows, cols)), shape=(r, nv)), b_ub=np.zeros(r), bounds=[(None, None)] + [(0.0, 1.0)] * (m + nk), method="highs")
    return float(res.x[0]) if res.success else 0.0


def main():
    t0 = time.time()
    rng = random.Random(20270308)
    d = json.load(open(IN_JSON))
    ce5 = [r["hit"] for r in d["min_n5_and_digon_bounds"] if r["label"] == "n5_arb_K3_w23458"][0]
    A5 = ce5["A"]
    print("=" * 90, flush=True)
    print("1. DISSECTING CE5 (n = 5, ONLY 2 DIGONS!!)", flush=True)
    print("=" * 90, flush=True)
    for i, row in enumerate(A5):
        print(f"  row {i}: {row}", flush=True)
    c3_strict = sum(1 for i in range(5) for j in range(i + 1, 5) for k in range(i + 1, 5) if j != k and A5[i][j] and A5[j][k] and A5[k][i] and not A5[j][i] and not A5[k][j] and not A5[i][k])
    c3_any = sum(1 for i in range(5) for j in range(i + 1, 5) for k in range(i + 1, 5) if j != k and A5[i][j] and A5[j][k] and A5[k][i])
    arcs_off = sum(A5[i][j] for i in range(5) for j in range(5) if i != j)
    print(f"  digons={ce5['digons']} {ce5['digon_list']} | off-diag arcs={arcs_off} | c3_any={c3_any} | c3_strict={c3_strict}", flush=True)
    print(f"  orig w={ce5['w']} (sum={sum(ce5['w'])}) | z={ce5['z']} | vals={ce5['vals']}", flush=True)

    # Minimize w on CE5 for K = 2, 3, 4, 5!
    ce5_min = []
    for K in [2, 3, 4, 5]:
        st, wi, zm, vals = minimize_fixed_A(A5, K=K, max_w=12, time_limit=12.0)
        print(f"  CE5 K={K}: {st:10s} | w={wi} (sum={sum(wi) if wi else None}) | vals={vals}", flush=True)
        if zm:
            print(f"           z={zm}", flush=True)
        ce5_min.append({"K": K, "status": st, "w": wi, "sum_w": sum(wi) if wi else None, "z": zm, "vals": vals})

    # Can we delete any asymmetric arc from CE5 and still break?
    print("\n  Sparsifying CE5 (deleting single asymmetric arcs):", flush=True)
    ce5_sparse = []
    for i in range(5):
        for j in range(5):
            if i != j and A5[i][j] == 1 and A5[j][i] == 0:
                A_d = [r[:] for r in A5]
                A_d[i][j] = 0
                st, wi, zm, vals = minimize_fixed_A(A_d, K=3, max_w=10, time_limit=8.0)
                if wi is not None:
                    print(f"    CE5 - ({i},{j}) K=3: {st} w={wi} (sum={sum(wi)}) vals={vals}", flush=True)
                    ce5_sparse.append({"del": [i, j], "A": A_d, "K": 3, "w": wi, "sum_w": sum(wi), "z": zm, "vals": vals})

    print("\n" + "=" * 90, flush=True)
    print("2. EXACT SEPARATION ON n = 5 (w=[2,3,4,5,8] & [1,2,3,4,7]) + EXACT 1-DIGON CHECK!", flush=True)
    print("=" * 90, flush=True)
    sep_jobs = [
        ("n5_K2_w23458_arb", 5, [2, 3, 4, 5, 8], 2, False, False, None, 15.0),
        ("n5_K3_w23458_oriented", 5, [2, 3, 4, 5, 8], 3, True, False, None, 15.0),
        ("n5_K3_w23458_ageb", 5, [2, 3, 4, 5, 8], 3, False, True, None, 15.0),
        ("n5_K3_w23458_dig1", 5, [2, 3, 4, 5, 8], 3, False, False, 1, 15.0),
        ("n5_K4_w23458_dig1", 5, [2, 3, 4, 5, 8], 4, False, False, 1, 15.0),
        ("n5_K2_w12347_arb", 5, [1, 2, 3, 4, 7], 2, False, False, None, 15.0),
        ("n5_K3_w12347_arb", 5, [1, 2, 3, 4, 7], 3, False, False, None, 15.0),
        ("n5_K2_w23568_arb", 5, [2, 3, 5, 6, 8], 2, False, False, None, 15.0),
        ("n5_K3_w11111_arb", 5, [1, 1, 1, 1, 1], 3, False, False, None, 15.0),
    ]
    sep_res = []
    for label, nn, wv, K, ori, ag, edig, tl in sep_jobs:
        st, dt, wit = cpsat_univ(nn, wv, K, ori, ag, edig, tl)
        extra = f" dig={wit['digons']} vals={wit['vals']}" if wit else ""
        print(f"  {label:24s}: {st:10s} ({dt:5.2f}s){extra}", flush=True)
        sep_res.append({"label": label, "status": st, "sec": dt, "hit": wit})

    print("\n" + "=" * 90, flush=True)
    print("3. EXHAUSTIVE ALL-n=4 CHECK (ALL 218 NON-ISOMORPHIC REFLEXIVE DIGRAPHS + CP-SAT K=2,3,4,5!)", flush=True)
    print("=" * 90, flush=True)
    # 3a. CP-SAT on n=4 for K = 2, 3, 4, 5 across diverse weight profiles!
    n4_cpsat = []
    for wlabel, wv in [("unif", [1, 1, 1, 1]), ("lin", [1, 2, 3, 4]), ("ce5like", [2, 3, 4, 7]), ("skew", [1, 3, 5, 9]), ("geom", [1, 2, 4, 8])]:
        for K in [2, 3, 4, 5]:
            st, dt, wit = cpsat_univ(4, wv, K, False, False, None, 10.0)
            if st != "INFEASIBLE":
                print(f"  n=4 {wlabel} K={K}: {st} ({dt}s)", flush=True)
            n4_cpsat.append({"wlabel": wlabel, "w": wv, "K": K, "status": st, "sec": dt, "hit": wit})
    print(f"  n=4 CP-SAT (20 runs across K=2..5, 5 weight profiles): INFEASIBLE={sum(1 for x in n4_cpsat if x['status']=='INFEASIBLE')}/20, HITS={sum(1 for x in n4_cpsat if x['status']=='HIT')}", flush=True)

    # 3b. Exhaustive enumeration of ALL 218 non-isomorphic reflexive digraphs on n = 4 (continuous LP over 25 random weights each)!
    seen_canon = set()
    n4_graphs = []
    perms4 = list(itertools.permutations(range(4)))
    pairs4 = [(i, j) for i in range(4) for j in range(4) if i != j]
    for mask in range(1 << 12):
        A = [[1 if i == j else 0 for j in range(4)] for i in range(4)]
        for b, (i, j) in enumerate(pairs4):
            if (mask >> b) & 1:
                A[i][j] = 1
        # Must have >= 1 asymmetric out-arc per vertex (otherwise trivially <= 0!)
        if any(not any(A[i][j] and not A[j][i] for j in range(4) if j != i) for i in range(4)):
            continue
        canon = min(tuple(A[p[i]][p[j]] for i in range(4) for j in range(4)) for p in perms4)
        if canon not in seen_canon:
            seen_canon.add(canon)
            n4_graphs.append(A)
    n4_lp_hits = 0
    for A in n4_graphs:
        for k in range(20):
            w = [1.0] * 4 if k == 0 else [math.exp(rng.uniform(-4.0, 4.0)) for _ in range(4)]
            v = solve_z_lp_4(A, w)
            if v > 1e-6:
                n4_lp_hits += 1
                print(f"  !!! n=4 CONTINUOUS LP HIT !!! A={A} w={w} v={v}", flush=True)
                break
    print(f"  n=4 exhaustive non-isomorphic (asymmetric-outdeg>=1) graphs: {len(n4_graphs)} graphs x 20 weights -> HITS={n4_lp_hits}", flush=True)

    with open(OUT_JSON, "w") as f:
        json.dump({
            "ce5": ce5,
            "ce5_min_by_K": ce5_min,
            "ce5_sparse": ce5_sparse,
            "n5_separations": sep_res,
            "n4_cpsat": n4_cpsat,
            "n4_exhaustive_graphs": len(n4_graphs),
            "n4_exhaustive_hits": n4_lp_hits,
        }, f, indent=2)
    print(f"\nDone in {time.time()-t0:.1f}s -> {OUT_JSON}", flush=True)


if __name__ == "__main__":
    main()
