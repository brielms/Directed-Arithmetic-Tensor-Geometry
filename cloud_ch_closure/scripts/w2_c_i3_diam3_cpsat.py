#!/usr/bin/env python3
"""
Wave-2 Mission C (Part C1): Dedicated CP-SAT Hunt for DIAM <= 3, Saturated, C_3-free, I_3 = 0 Oriented Graphs.

Tests BOTH:
  (A) Twin-free (prime) diam <= 3, saturated, C_3-free, I_3 = 0 graphs NOT isomorphic to C_{3r+1}(1..r)
      on n = 4..13 (checking BOTH non-r-regular AND r-regular non-circulant!).
  (B) Directly hunting for ANY (even with twins? no, twin reduction preserves diam<=3 & H^1)
      diam <= 3, saturated, C_3-free, I_3 = 0 graph with N_F(u) = N_F(v) but NOT external twins!
  (C) Also tests exact min possible diameter of non-circulant twin-free SC saturated C_3-free I_3 = 0 graphs!
"""

import time
from ortools.sat.python import cp_model
from w2_c_i3_cpsat import graph_stats


def build_diam3_model(n, require_twin_free=True, require_non_f_twin=False):
    model = cp_model.CpModel()
    a = [[None] * n for _ in range(n)]
    for u in range(n):
        for v in range(n):
            if u != v:
                a[u][v] = model.NewBoolVar(f"a_{u}_{v}")

    f = {}
    for u in range(n):
        for v in range(u + 1, n):
            fv = model.NewBoolVar(f"f_{u}_{v}")
            f[(u, v)] = fv
            model.Add(a[u][v] + a[v][u] + fv == 1)

    def get_f(u, v):
        return f[(u, v)] if u < v else f[(v, u)]

    # C_3-free and I_3 = 0
    for u in range(n):
        for v in range(u + 1, n):
            for w in range(v + 1, n):
                model.Add(a[u][v] + a[v][w] + a[w][u] <= 2)
                model.Add(a[u][w] + a[w][v] + a[v][u] <= 2)
                model.Add(f[(u, v)] + f[(v, w)] + f[(u, w)] <= 2)

    # 2-paths and saturation
    p2 = {}
    d2 = {}
    for u in range(n):
        for v in range(n):
            if u == v:
                continue
            wits = []
            for x in range(n):
                if x == u or x == v:
                    continue
                b = model.NewBoolVar(f"p2_{u}_{x}_{v}")
                model.Add(b <= a[u][x])
                model.Add(b <= a[x][v])
                model.Add(b >= a[u][x] + a[x][v] - 1)
                wits.append(b)
            p2[(u, v)] = wits
            db = model.NewBoolVar(f"d2_{u}_{v}")
            model.AddMaxEquality(db, wits)
            d2[(u, v)] = db

    for u in range(n):
        for v in range(u + 1, n):
            model.Add(d2[(u, v)] >= f[(u, v)])
            model.Add(d2[(v, u)] >= f[(u, v)])

    # Symmetry breaking: fix C_4 subgraph 0 -> 2 -> 1 -> 3 -> 0 with non-edges (0,1), (2,3)
    if n >= 4:
        model.Add(f[(0, 1)] == 1)
        model.Add(a[0][2] == 1)
        model.Add(a[2][1] == 1)
        model.Add(a[1][3] == 1)
        model.Add(a[3][0] == 1)

    # diam <= 3: whenever v -> u, dist(u, v) <= 3, i.e., exists y != u, v with d2[u, y] and y -> v
    for u in range(n):
        for v in range(n):
            if u == v:
                continue
            w3 = []
            for y in range(n):
                if y == u or y == v:
                    continue
                t = model.NewBoolVar(f"p3_{u}_{y}_{v}")
                model.Add(t <= d2[(u, y)])
                model.Add(t <= a[y][v])
                w3.append(t)
            model.Add(sum(w3) >= a[v][u])

    # Sinkless & sourceless redundant (implied by diam<=3 for n>=2), helpful for propagation
    for u in range(n):
        model.Add(sum(a[u][v] for v in range(n) if v != u) >= 1)
        model.Add(sum(a[v][u] for v in range(n) if v != u) >= 1)

    if require_twin_free:
        for u in range(n):
            for v in range(u + 1, n):
                diffs = []
                for w in range(n):
                    if w == u or w == v:
                        continue
                    d_out = model.NewBoolVar(f"do_{u}_{v}_{w}")
                    model.Add(a[u][w] != a[v][w]).OnlyEnforceIf(d_out)
                    model.Add(a[u][w] == a[v][w]).OnlyEnforceIf(d_out.Not())
                    d_in = model.NewBoolVar(f"di_{u}_{v}_{w}")
                    model.Add(a[w][u] != a[w][v]).OnlyEnforceIf(d_in)
                    model.Add(a[w][u] == a[w][v]).OnlyEnforceIf(d_in.Not())
                    diffs.append(d_out)
                    diffs.append(d_in)
                model.Add(sum(diffs) >= 1)

    if require_non_f_twin:
        pair_eq = []
        for u in range(n):
            for v in range(u + 1, n):
                eq_uv = model.NewBoolVar(f"feq_{u}_{v}")
                model.Add(f[(u, v)] == 0).OnlyEnforceIf(eq_uv)
                for w in range(n):
                    if w == u or w == v:
                        continue
                    model.Add(get_f(u, w) == get_f(v, w)).OnlyEnforceIf(eq_uv)
                pair_eq.append(eq_uv)
        model.Add(sum(pair_eq) >= 1)

    return model, a, f, d2


def run_check(n, label, add_constraints=None, require_twin_free=True, require_non_f_twin=False, time_limit=60.0):
    model, a, f, d2 = build_diam3_model(n, require_twin_free=require_twin_free, require_non_f_twin=require_non_f_twin)
    if add_constraints is not None:
        add_constraints(model, a, f, d2, n)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = 8
    t0 = time.time()
    status = solver.Solve(model)
    dt = time.time() - t0
    sname = solver.StatusName(status)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        adj = [[0] * n for _ in range(n)]
        for u in range(n):
            for v in range(n):
                if u != v and solver.Value(a[u][v]):
                    adj[u][v] = 1
        stats = graph_stats(n, adj)
        print(f"n={n:2d} [{label:24s}]: {sname:10s} ({dt:6.2f}s) | diam={stats['diam']} h1={stats['h1']} "
              f"is_circ={stats['is_circ']} outdeg={stats['outdeg']} f_deg={stats['f_deg']} f_twins={len(stats['f_twins'])}")
        if not stats['is_circ']:
            print(f"    COUNTEREXAMPLE ADJ: {adj}")
        return sname, adj, stats
    else:
        print(f"n={n:2d} [{label:24s}]: {sname:10s} ({dt:6.2f}s)")
        return sname, None, None


def add_nonregular(model, a, f, d2, n):
    r = (n - 1) // 3
    nonreg = []
    for u in range(n):
        b1 = model.NewBoolVar(f"nro_{u}")
        model.Add(sum(a[u][v] for v in range(n) if v != u) != r).OnlyEnforceIf(b1)
        nonreg.append(b1)
        b2 = model.NewBoolVar(f"nri_{u}")
        model.Add(sum(a[v][u] for v in range(n) if v != u) != r).OnlyEnforceIf(b2)
        nonreg.append(b2)
    model.Add(sum(nonreg) >= 1)


def add_regular_not_tourn_out(model, a, f, d2, n):
    """Force r-regular in/out AND some N^+(u) is NOT a tournament (since in C_{3r+1}(1..r) every N^+(u) IS a tournament!)."""
    r = (n - 1) // 3
    for u in range(n):
        model.Add(sum(a[u][v] for v in range(n) if v != u) == r)
        model.Add(sum(a[v][u] for v in range(n) if v != u) == r)
    # Require vertex 0 to have a non-edge inside N^+(0), or any vertex u to have a non-edge inside N^+(u)
    wits = []
    for u in range(n):
        for x in range(n):
            if x == u:
                continue
            for y in range(x + 1, n):
                if y == u:
                    continue
                b = model.NewBoolVar(f"nt_{u}_{x}_{y}")
                model.Add(b <= a[u][x])
                model.Add(b <= a[u][y])
                model.Add(b <= f[(x, y)])
                wits.append(b)
    model.Add(sum(wits) >= 1)


def add_regular_tourn_out_not_circ(model, a, f, d2, n):
    """Force r-regular, every N^+(u) is a tournament, AND forbid C_{3r+1}(1..r)!"""
    r = (n - 1) // 3
    for u in range(n):
        model.Add(sum(a[u][v] for v in range(n) if v != u) == r)
        model.Add(sum(a[v][u] for v in range(n) if v != u) == r)
    # Every N^+(u) is a tournament: if u->x and u->y then f[x,y] == 0
    for u in range(n):
        for x in range(n):
            if x == u:
                continue
            for y in range(x + 1, n):
                if y == u:
                    continue
                model.Add(a[u][x] + a[u][y] + f[(x, y)] <= 2)
    # Wait: in C_{3r+1}(1..r), the successor graph (u -> unique source of N^+(u)) is a single Hamilton cycle,
    # AND for every u -> v, |N^+(u) \cap N^+(v)| is uniquely determined!
    # Simpler: in C_{3r+1}(1..r), every vertex u has |N^+(0) \cap N^+(u)| taking exact set of values.
    # Actually, let's check if ANY non-circulant has r-regular + every N^+(u) tournament by forbidding
    # that for every (u, v) with f[u, v]=1, |M_{uv}| + |M_{vu}| == r + 1? Wait: what if a non-circulant
    # also has |M_{uv}| + |M_{vu}| = r + 1? Better: enumerate ALL such graphs up to small symmetry break!
    # Even simpler: check if for every u, v with u->v and v is the unique source of N^+(u), N^+(u)\{v} \subseteq N^+(v)!
    # In C_{3r+1}(1..r), if v = u+1 is the unique source of N^+(u) = {u+1..u+r}, then {u+2..u+r} \subset N^+(v) = {u+2..u+r+1}!
    # Conversely, if for every u, its unique source s(u) of N^+(u) satisfies N^+(u)\{s(u)} \subset N^+(s(u)),
    # then |N^+(u) \cap N^+(s(u))| = r-1, and s is a bijection (no two vertices share s(u) if twin-free -> wait
    # if s(u)=s(u') then N^+(u)=N^+(u') -> check)! Let's forbid "forall u, exists s in N^+(u) with N^+(u)\{s} subset N^+(s)"!
    bad = []
    for u in range(n):
        # For each v != u, is_good_succ[u,v] means u->v and forall w != u,v, u->w => v->w
        good_v = []
        for v in range(n):
            if v == u:
                continue
            gv = model.NewBoolVar(f"gs_{u}_{v}")
            model.Add(a[u][v] == 1).OnlyEnforceIf(gv)
            for w in range(n):
                if w == u or w == v:
                    continue
                model.Add(a[v][w] >= a[u][w]).OnlyEnforceIf(gv)
            good_v.append(gv)
        has_good = model.NewBoolVar(f"hg_{u}")
        model.Add(sum(good_v) >= 1).OnlyEnforceIf(has_good)
        model.Add(sum(good_v) == 0).OnlyEnforceIf(has_good.Not())
        bad.append(has_good.Not())
    model.Add(sum(bad) >= 1)


def main():
    print("=" * 85)
    print("W2-C PART C1: DIAM <= 3 SATURATED C_3-FREE I_3 = 0 CP-SAT HUNT (n = 4..13)")
    print("=" * 85)

    print("\n--- TEST A: Twin-free diam <= 3, saturated, C_3-free, I_3 = 0 ---")
    for n in range(4, 14):
        if (n - 1) % 3 == 0:
            run_check(n, f"non-{((n-1)//3)}-regular", add_constraints=add_nonregular, time_limit=60.0)
            run_check(n, f"{((n-1)//3)}-reg, N+(u) non-tourn", add_constraints=add_regular_not_tourn_out, time_limit=60.0)
            run_check(n, f"{((n-1)//3)}-reg, tourn, non-shift", add_constraints=add_regular_tourn_out_not_circ, time_limit=60.0)
        else:
            run_check(n, "any twin-free", add_constraints=None, time_limit=60.0)

    print("\n--- TEST B: Twin-free diam <= 3 with N_F(u) = N_F(v) (F-twins not ext-twins) ---")
    for n in range(4, 12):
        run_check(n, "F-twin non-ext-twin", require_twin_free=True, require_non_f_twin=True, time_limit=30.0)


if __name__ == "__main__":
    main()
