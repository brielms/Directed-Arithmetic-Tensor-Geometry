#!/usr/bin/env python3
"""
Wave-2 Mission C (Part C1): Minimal Axiom Probe for Lemma A (N+(u) is a tournament).

Tests WHICH EXACT subset of the diam <= 3 constraints (with C_3-free + I_3 = 0) ALREADY kills
the configuration {u -> a, u -> b, {a, b} in F}:
  - Test 1: ONLY "every arc v -> w lies in a directed C_4" (no constraint on non-edges at all!)
  - Test 2: ONLY "every non-edge {x, y} has dist(x, y) <= 3 and dist(y, x) <= 3" (no constraint on arcs!)
  - Test 3: "every arc lies in a C_4" + "dist(b, a) <= 3" (just ONE non-edge!)
  - Test 4: "every arc lies in a C_4" + "every non-edge has dist <= 2" (saturation)
  - Test 5: ONLY "every vertex has a directed C_4 on arcs incident to u" + ...
"""

import time
from ortools.sat.python import cp_model


def run_core_test(n, mode):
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

    for u in range(n):
        for v in range(u + 1, n):
            for w in range(v + 1, n):
                model.Add(a[u][v] + a[v][w] + a[w][u] <= 2)
                model.Add(a[u][w] + a[w][v] + a[v][u] <= 2)
                model.Add(f[(u, v)] + f[(v, w)] + f[(u, w)] <= 2)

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
            db = model.NewBoolVar(f"d2_{u}_{v}")
            model.AddMaxEquality(db, wits)
            d2[(u, v)] = db

    d3 = {}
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
                model.Add(t >= d2[(u, y)] + a[y][v] - 1)
                w3.append(t)
            b3 = model.NewBoolVar(f"d3_{u}_{v}")
            model.AddMaxEquality(b3, w3)
            d3[(u, v)] = b3

    # Violation: 0 -> 1, 0 -> 2, f[1, 2] == 1
    model.Add(a[0][1] == 1)
    model.Add(a[0][2] == 1)
    model.Add(f[(1, 2)] == 1)

    if mode == "arcs_C4_only":
        for u in range(n):
            for v in range(n):
                if u != v:
                    model.Add(d3[(v, u)] >= a[u][v])
    elif mode == "nonedges_d3_only":
        for u in range(n):
            for v in range(u + 1, n):
                model.Add(d2[(u, v)] + d3[(u, v)] >= f[(u, v)])
                model.Add(d2[(v, u)] + d3[(v, u)] >= f[(u, v)])
    elif mode == "full_diam3":
        for u in range(n):
            for v in range(n):
                if u != v:
                    model.Add(a[u][v] + d2[(u, v)] + d3[(u, v)] >= 1)
    elif mode == "arcs_C4_plus_sat":
        for u in range(n):
            for v in range(n):
                if u != v:
                    model.Add(d3[(v, u)] >= a[u][v])
        for u in range(n):
            for v in range(u + 1, n):
                model.Add(d2[(u, v)] >= f[(u, v)])
                model.Add(d2[(v, u)] >= f[(u, v)])
    elif mode == "arcs_C4_plus_d3_12_21":
        for u in range(n):
            for v in range(n):
                if u != v:
                    model.Add(d3[(v, u)] >= a[u][v])
        model.Add(d2[(1, 2)] + d3[(1, 2)] >= 1)
        model.Add(d2[(2, 1)] + d3[(2, 1)] >= 1)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = 10.0
    solver.parameters.num_search_workers = 8
    t0 = time.time()
    st = solver.Solve(model)
    dt = time.time() - t0
    adj = None
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        adj = [[0] * n for _ in range(n)]
        for u in range(n):
            for v in range(n):
                if u != v and solver.Value(a[u][v]):
                    adj[u][v] = 1
    return solver.StatusName(st), dt, adj


def main():
    for mode in ["arcs_C4_only", "arcs_C4_plus_d3_12_21", "full_diam3", "arcs_C4_plus_sat", "nonedges_d3_only"]:
        print(f"\n=== Mode: {mode} ===")
        for n in range(4, 10):
            st, dt, adj = run_core_test(n, mode)
            print(f"  n={n}: {st:10s} ({dt:5.2f}s)", end="")
            if adj is not None:
                print(f" | SAT EX: {adj}")
                break
            else:
                print()


if __name__ == "__main__":
    main()
