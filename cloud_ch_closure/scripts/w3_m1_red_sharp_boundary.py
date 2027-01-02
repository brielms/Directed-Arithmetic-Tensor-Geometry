#!/usr/bin/env python3
"""W3-M1-RED — Razor-Sharp Boundary Separation Script:
  1. Sparsest Q6 minimization: test Q6 minus (1,2), minus (2,0), and minus BOTH {(1,2), (2,0)}!
  2. Exact minimum n = 5 check (K = 2, 3 across diverse Q6-like weights) & minimum digons at n = 6 (digons = 1, 2 at K = 2, 3)!
  3. CRITICAL TEST: A_asym-fixed sub-regime (z = 1 on E_1(A), DIGONS ALLOWED!) at n = 5, 6, 7, 8 (K = 2, 3)!
  4. CRITICAL TEST: What if we ONLY forbid digons inside A, OR allow digons in A while forbidding z < 1 on E_1(A)?
     WAIT: ALSO test the "no-digon-hub" / "symmetric-on-digons" check AND test whether ANY 2-digon graph at n = 6 breaks UnivCFZ!
"""

from __future__ import annotations

import json
import os
import time
from fractions import Fraction

from ortools.sat.python import cp_model

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
OUT_JSON = os.path.join(SCRIPT_DIR, "w3_m1_red_sharp_boundary_results.json")

Q6_A = [
    [1, 0, 0, 0, 0, 1],
    [0, 1, 1, 0, 1, 0],
    [1, 0, 1, 1, 0, 1],
    [1, 0, 0, 1, 0, 1],
    [0, 0, 1, 0, 1, 1],
    [0, 1, 1, 1, 1, 1],
]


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
    s.parameters.num_search_workers = 2
    st = s.solve(model)
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        wi = [int(s.value(v)) for v in w]
        zm = {E[ei]: Fraction(s.value(z[ei]), K) for ei in range(len(E)) if s.value(z[ei]) > 0}
        vals = exact_eval_univ(A, wi, zm)
        assert min(vals) > 0
        return s.status_name(st), wi, {f"{i},{j}": str(v) for (i, j), v in zm.items()}, [str(v) for v in vals]
    return s.status_name(st), None, None, None


def cpsat_univ(n: int, w_vec: list[int], K: int = 2, exact_digons: int | None = None, ageb_only: bool = False, time_limit: float = 20.0):
    model = cp_model.CpModel()
    a = [[None if i == j else model.new_bool_var(f"a_{i}_{j}") for j in range(n)] for i in range(n)]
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
    if K == 2:
        b1s, b2s = [], []
        for i in range(n):
            for j in range(n):
                if i == j:
                    continue
                b1 = model.new_bool_var(f"b1_{i}_{j}")
                model.add(z[i][j] == 1).only_enforce_if(b1)
                model.add(z[i][j] != 1).only_enforce_if(b1.negated())
                b1s.append(b1)
                b2 = model.new_bool_var(f"b2_{i}_{j}")
                model.add(z[i][j] == 2).only_enforce_if(b2)
                model.add(z[i][j] != 2).only_enforce_if(b2.negated())
                b2s.append(b2)
        model.add_bool_or(b1s)
        model.add_bool_or(b2s)
    for i in range(n):
        model.add(sum(w_vec[j] * z[i][j] for j in range(n) if j != i) - sum(w_vec[k] * y[i][k] for k in range(n) if k != i) >= 1)
    s = cp_model.CpSolver()
    s.parameters.max_time_in_seconds = time_limit
    s.parameters.num_search_workers = 2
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


def main():
    t0 = time.time()
    out = {"sparsest_q6": [], "min_n5_and_digon_bounds": [], "ageb_digons_allowed": []}

    print("=" * 90, flush=True)
    print("1. SPARSEST 6-VERTEX COUNTEREXAMPLE (DELETING (1,2), (2,0), AND BOTH FROM Q6!)", flush=True)
    print("=" * 90, flush=True)
    for label, dels in [("Q6_del_12", [(1, 2)]), ("Q6_del_20", [(2, 0)]), ("Q6_del_both", [(1, 2), (2, 0)])]:
        A_s = [r[:] for r in Q6_A]
        for u, v in dels:
            A_s[u][v] = 0
        arcs = sum(A_s[i][j] for i in range(6) for j in range(6) if i != j)
        for K in [2, 3, 4, 5]:
            st, wi, zm, vals = minimize_fixed_A(A_s, K=K, max_w=12, time_limit=10.0)
            print(f"  {label:12s} (off-diag arcs={arcs:2d}, K={K}): {st:10s} w={wi} sum={sum(wi) if wi else None} vals={vals}", flush=True)
            out["sparsest_q6"].append({"label": label, "arcs": arcs, "K": K, "status": st, "A": A_s, "w": wi, "sum_w": sum(wi) if wi else None, "z": zm, "vals": vals})

    print("\n" + "=" * 90, flush=True)
    print("2. EXACT n = 5 CLOSURE & n = 6 MIN-DIGON COUNT (1 DIGON vs 2 DIGONS!)", flush=True)
    print("=" * 90, flush=True)
    jobs2 = [
        ("n5_arb_K2_w11234", 5, [1, 1, 2, 3, 4], 2, None, False, 15.0),
        ("n5_arb_K3_w11234", 5, [1, 1, 2, 3, 4], 3, None, False, 15.0),
        ("n5_arb_K3_w12346", 5, [1, 2, 3, 4, 6], 3, None, False, 15.0),
        ("n5_arb_K3_w23458", 5, [2, 3, 4, 5, 8], 3, None, False, 15.0),
        ("n6_dig1_K2_wq6", 6, [2, 3, 4, 5, 6, 8], 2, 1, False, 20.0),
        ("n6_dig1_K3_w122445", 6, [1, 2, 2, 4, 4, 5], 3, 1, False, 20.0),
        ("n6_dig2_K2_wq6", 6, [2, 3, 4, 5, 6, 8], 2, 2, False, 20.0),
        ("n6_dig2_K3_w122445", 6, [1, 2, 2, 4, 4, 5], 3, 2, False, 20.0),
    ]
    for label, nn, wv, K, edig, ag, tl in jobs2:
        st, dt, wit = cpsat_univ(nn, wv, K, exact_digons=edig, ageb_only=ag, time_limit=tl)
        extra = f" dig={wit['digons']} vals={wit['vals']}" if wit else ""
        print(f"  {label:20s} (n={nn}, K={K}, dig={edig}): {st:10s} ({dt:5.2f}s){extra}", flush=True)
        out["min_n5_and_digon_bounds"].append({"label": label, "n": nn, "K": K, "w": wv, "exact_digons": edig, "status": st, "sec": dt, "hit": wit})

    print("\n" + "=" * 90, flush=True)
    print("3. CRITICAL TEST: A_asym-FIXED (z = 1 on E_1(A), DIGONS ALLOWED!) ON n = 5, 6, 7, 8!", flush=True)
    print("=" * 90, flush=True)
    jobs3 = [
        ("n5_ageb_K2_w12345", 5, [1, 2, 3, 4, 5], 2, 15.0),
        ("n6_ageb_K2_unif", 6, [1] * 6, 2, 20.0),
        ("n6_ageb_K2_wq6", 6, [2, 3, 4, 5, 6, 8], 2, 20.0),
        ("n6_ageb_K2_obs6", 6, [3, 4, 4, 9, 11, 14], 2, 20.0),
        ("n6_ageb_K3_wq6", 6, [1, 2, 2, 4, 4, 5], 3, 20.0),
        ("n7_ageb_K2_wce7", 7, [1, 2, 3, 5, 5, 7, 9], 2, 20.0),
        ("n7_ageb_K2_obs6ext", 7, [3, 4, 4, 7, 9, 11, 14], 2, 20.0),
        ("n7_ageb_K2_geom", 7, [1, 2, 4, 8, 16, 32, 64], 2, 20.0),
        ("n8_ageb_K2_g8w", 8, [1, 1, 4, 11, 11, 13, 20, 20], 2, 20.0),
    ]
    for label, nn, wv, K, tl in jobs3:
        st, dt, wit = cpsat_univ(nn, wv, K, exact_digons=None, ageb_only=True, time_limit=tl)
        extra = f" dig={wit['digons']} vals={wit['vals']}" if wit else ""
        print(f"  {label:20s} (n={nn}, K={K}, w={wv}): {st:10s} ({dt:5.2f}s){extra}", flush=True)
        out["ageb_digons_allowed"].append({"label": label, "n": nn, "K": K, "w": wv, "status": st, "sec": dt, "hit": wit})

    with open(OUT_JSON, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nDone in {time.time()-t0:.1f}s -> {OUT_JSON}", flush=True)


if __name__ == "__main__":
    main()
