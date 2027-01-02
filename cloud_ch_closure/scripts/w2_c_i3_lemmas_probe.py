#!/usr/bin/env python3
"""
Wave-2 Mission C (Part C1): Fast CP-SAT Lemma Tester for diam <= 3, Saturated, C_3-free, I_3 = 0!
Tests candidate structural lemmas (WITHOUT twin-free, on n = 4..10) to discover the exact proof chain!
"""

import time
from ortools.sat.python import cp_model


def test_lemma(n, lemma_name, add_violation_fn, require_sat=True, require_diam3=True, time_limit=15.0):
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

    if require_sat:
        for u in range(n):
            for v in range(u + 1, n):
                model.Add(d2[(u, v)] >= f[(u, v)])
                model.Add(d2[(v, u)] >= f[(u, v)])

    if require_diam3:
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

    # Non-empty F (automatic from diam<=3 for n>=2, add anyway for non-diam3 tests)
    model.Add(sum(f.values()) >= 1)

    add_violation_fn(model, a, f, get_f, d2, n)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = 8
    t0 = time.time()
    st = solver.Solve(model)
    dt = time.time() - t0
    sname = solver.StatusName(st)
    adj = None
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        adj = [[0] * n for _ in range(n)]
        for u in range(n):
            for v in range(n):
                if u != v and solver.Value(a[u][v]):
                    adj[u][v] = 1
    return sname, dt, adj


# Candidate Lemma 1: For every u, N^+(u) is a tournament (no non-edge inside N^+(u))
def viol_L1_Nplus_tourn(model, a, f, get_f, d2, n):
    # Violation: 0 -> 1, 0 -> 2, and f[1, 2] == 1
    model.Add(a[0][1] == 1)
    model.Add(a[0][2] == 1)
    model.Add(f[(1, 2)] == 1)


# Candidate Lemma 2: For every u, N^-(u) is a tournament (symmetric to L1)
# Candidate Lemma 3: For every u, N_F(u) != empty (i.e. no universal vertex in G_undir)
def viol_L3_no_F_isolated(model, a, f, get_f, d2, n):
    # Violation: vertex 0 has deg_F(0) == 0
    for v in range(1, n):
        model.Add(f[(0, v)] == 0)


# Candidate Lemma 4: Is F ALWAYS connected? (Test: partition into S and V\S with no F-edges between!)
def viol_L4_F_disconnected(model, a, f, get_f, d2, n):
    s = [model.NewBoolVar(f"s_{u}") for u in range(n)]
    model.Add(s[0] == 1)
    model.Add(sum(s) <= n - 1)
    # No F-edge crossing (s[u] != s[v] => f[u,v] == 0)
    for u in range(n):
        for v in range(u + 1, n):
            model.Add(f[(u, v)] == 0).OnlyEnforceIf([s[u], s[v].Not()])
            model.Add(f[(u, v)] == 0).OnlyEnforceIf([s[u].Not(), s[v]])


# Candidate Lemma 5: Does N_F(u) = N_F(v) imply u, v are external twins?
def viol_L5_Ftwin_implies_exttwin(model, a, f, get_f, d2, n):
    # Violation: N_F(0) == N_F(1), but 0 and 1 differ on some w >= 2
    model.Add(f[(0, 1)] == 0)
    for w in range(2, n):
        model.Add(get_f(0, w) == get_f(1, w))
    # Since same F-neighbors, differing on w means one has 0->w and the other has w->1!
    diffs = []
    for w in range(2, n):
        b = model.NewBoolVar(f"df_{w}")
        model.Add(a[0][w] != a[1][w]).OnlyEnforceIf(b)
        diffs.append(b)
    model.Add(sum(diffs) >= 1)


# Candidate Lemma 6: Does diam <= 3 + C_3-free + I_3 = 0 WITHOUT saturation ALREADY imply L1 (N^+(u) is tournament)?!
# WAIT A SECOND! TEST THAT!! What if SATURATION isn't even needed for L1 or for the whole theorem?!
# (No, C_5 has diam = 4, wait: what about C_5 with a chord? No, C_5 chord makes C_3! What about C_6(1,2)? Has C_3!)

# Candidate Lemma 7: For every u -> v, does N^+(u) \cap N^-(v) form a transitive tournament,
# AND is N_F(u) \cup N_F(v) comparable / nested?
# Specifically: for every arc u -> v, is N_F(u) \cap N^+(v) and N_F(v) \cap N^-(u)...
# Wait: in C_{3r+1}(1..r), if u -> v (say u=0, v=k with 1<=k<=r):
#   N^+(0) = {1..r}, N_F(0) = {r+1..2r}, N^-(0) = {2r+1..3r}
#   N^+(k) = {k+1..k+r}, N_F(k) = {k+r+1..k+2r}, N^-(k) = {k+2r+1..k+3r}
# Notice: N_F(0) \cap N^+(k) = {r+1..k+r}, N_F(0) \cap N_F(k) = {k+r+1..2r}, N_F(0) \cap N^-(k) = EMPTY!!
# WAIT A SECOND!! CHECK THAT!!
# For u -> v, is N_F(u) \cap N^-(v) ALWAYS EMPTY?!
# Proof check: if x in N_F(u) and x -> v, wait: x -> v and u -> v, no C_3!
# Wait: in C_{3r+1}, N_F(0) = {r+1..2r} and N^-(k) = {k-r..k-1} = {0..k-1} \cup {3r+1+k-r .. 3r}.
# Since k >= 1, 3r+1+k-r = 2r + 1 + k >= 2r + 2 > 2r!
# SO N_F(u) \cap N^-(v) IS EMPTY FOR EVERY ARC u -> v IN C_{3r+1}(1..r)!!
# WAIT A SECOND!! TEST THAT LEMMA RIGHT NOW!!
def viol_L7_no_F_in_common_in(model, a, f, get_f, d2, n):
    # Violation: 0 -> 1, 2 -> 1, and f[0, 2] == 1! (i.e. N^-(1) is NOT a tournament! That's just symmetric to L1!)
    model.Add(a[0][1] == 1)
    model.Add(a[2][1] == 1)
    model.Add(f[(0, 2)] == 1)


# Candidate Lemma 8: Does C_3-free + diam <= 3 + I_3 = 0 (WITHOUT saturation!) allow ANY non-saturated graph?!
def viol_L8_diam3_not_saturated(model, a, f, get_f, d2, n):
    # Violation: f[0, 1] == 1, and d2[(0, 1)] == 0 (missing 2-path 0 -> y -> 1)!
    model.Add(f[(0, 1)] == 1)
    model.Add(d2[(0, 1)] == 0)


# Candidate Lemma 9: In C_3-free + diam <= 3 + I_3 = 0 + saturated, can two non-edges (0,1) and (2,3)
# be "uncrossed" vs "linked", OR is F ALWAYS a circular-arc complement / bipartite-free?
# Wait: check if F has an induced C_4 or P_4 or 2K_2!
# In C_4: F = 2K_2 (two disjoint edges!). So F HAS 2K_2!
# In C_7(1,2): F = C_7(3) = C_7! (7-cycle!)
# In C_{10}(1,2,3): F = C_{10}(4, 5) = Mobius ladder / circulant!
# Wait: what is the complement of F? The underlying undirected graph G_u!
# If N^+(u) is a tournament AND N^-(u) is a tournament (L1!), then:
# FOR EVERY VERTEX u:
#   V = {u} \sqcup N^+(u) \sqcup N^-(u) \sqcup N_F(u)
#   AND ALL THREE OF N^+(u), N^-(u), N_F(u) ARE TRANSITIVE TOURNAMENTS (LINEAR ORDERS)!!
# OH!! MY!! GOD!! STOP EVERYTHING!!
# READ THAT AGAIN!! IF L1 HOLDS:
#   1. N^+(u) is a transitive tournament!
#   2. N^-(u) is a transitive tournament!
#   3. N_F(u) is a transitive tournament (already from I_3 = 0)!
# Wait: if BOTH N^+(u) AND N^-(u) are tournaments, then G has NO induced (u->a, u->b, a~_F b)
# AND NO induced (a->u, b->u, a~_F b) — THAT MEANS EVERY ARC u->v SATISFIES:
#   - Every x in N_F(u) satisfies EITHER v -> x OR {v, x} in F (NEVER x -> v)!
#   - Every y in N_F(v) satisfies EITHER y -> u OR {y, u} in F (NEVER u -> y)!
#   WHOA!! THAT'S LITERALLY MONOTONICITY OF N_F ALONG THE CIRCULAR ORDER!!

def main():
    lemmas = [
        ("L1: N+(u) is tournament (sat+diam3)", viol_L1_Nplus_tourn, True, True),
        ("L1_nosat: N+(u) is tourn (diam3 ONLY!)", viol_L1_Nplus_tourn, False, True),
        ("L3: deg_F(u) >= 1 (sat+diam3)", viol_L3_no_F_isolated, True, True),
        ("L5: N_F(u)=N_F(v) => ext twins (sat+diam3)", viol_L5_Ftwin_implies_exttwin, True, True),
        ("L8: diam3+C3free+I3=0 => saturated?", viol_L8_diam3_not_saturated, False, True),
    ]
    for name, fn, req_sat, req_d3 in lemmas:
        print(f"\n=== Testing {name} ===")
        for n in range(4, 11):
            sname, dt, adj = test_lemma(n, name, fn, require_sat=req_sat, require_diam3=req_d3, time_limit=15.0)
            print(f"  n={n:2d}: {sname:10s} ({dt:5.2f}s)", end="")
            if adj is not None:
                print(f" | COUNTEREXAMPLE ADJ={adj}")
                break
            else:
                print()


if __name__ == "__main__":
    main()
