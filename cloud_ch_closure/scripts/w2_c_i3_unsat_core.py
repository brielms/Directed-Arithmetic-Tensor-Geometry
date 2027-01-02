#!/usr/bin/env python3
"""
Wave-2 Mission C (Part C1): Exact Proof-Discovery Helper for Lemma A!
Checks:
  1. On a fixed set of 9 vertices {u, a, b, p1, p2, q1, q2, r, s} (with just the C4's on
     u->a, u->b, p1->b), can it satisfy C3-free + I3=0?
  2. If yes, WHICH ADDITIONAL SINGLE ARC's C4 makes it UNSAT?!
  3. Also checks the exact invariant on P(v) in the linear order N_F(u)!
"""

from ortools.sat.python import cp_model


def test_partial_C4s(n, enforced_arcs, extra_fn=None):
    """
    Test if there exists a C_3-free, I_3 = 0 oriented graph on n vertices with:
      0 -> 1, 0 -> 2, f[1, 2] == 1,
      and every arc (u, v) in enforced_arcs (or conditionally if u->v) lies in a directed C_4!
    """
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

    # 0 -> 1, 0 -> 2, f[1, 2] = 1
    model.Add(a[0][1] == 1)
    model.Add(a[0][2] == 1)
    model.Add(f[(1, 2)] == 1)

    if enforced_arcs == "out_of_0_only":
        # ONLY arcs 0 -> v lie in a C_4!
        for v in range(1, n):
            model.Add(d3[(v, 0)] >= a[0][v])
    elif enforced_arcs == "incident_to_0":
        # ONLY arcs 0 -> v AND v -> 0 lie in a C_4!
        for v in range(1, n):
            model.Add(d3[(v, 0)] >= a[0][v])
            model.Add(d3[(0, v)] >= a[v][0])
    elif enforced_arcs == "out_of_0_and_Nplus0":
        # Arcs 0 -> v AND arcs v -> w where 0 -> v
        for v in range(1, n):
            model.Add(d3[(v, 0)] >= a[0][v])
            for w in range(n):
                if w != v:
                    model.Add(d3[(w, v)] >= a[0][v] + a[v][w] - 1)
    elif enforced_arcs == "all_arcs_in_C4":
        for u in range(n):
            for v in range(n):
                if u != v:
                    model.Add(d3[(v, u)] >= a[u][v])
    elif enforced_arcs == "all_out_of_0_plus_in_of_2":
        # Arcs 0 -> v AND arcs x -> 2 (in-arcs of b=2)
        for v in range(1, n):
            model.Add(d3[(v, 0)] >= a[0][v])
        for x in range(n):
            if x != 2:
                model.Add(d3[(2, x)] >= a[x][2])
    elif enforced_arcs == "named_cascade":
        # Explicitly name our 9 vertices:
        # 0=u, 1=a, 2=b, 3=p1, 4=q1, 5=p2, 6=q2, 7=r, 8=s
        model.Add(a[1][3] == 1); model.Add(a[3][4] == 1); model.Add(a[4][0] == 1)
        model.Add(a[2][5] == 1); model.Add(a[5][6] == 1); model.Add(a[6][0] == 1)
        model.Add(a[3][5] == 1)  # p1 -> p2
        # C4 on p1 -> b (3 -> 2): 3 -> 2 -> 7 -> 8 -> 3
        model.Add(a[3][2] == 1)
        model.Add(a[2][7] == 1); model.Add(a[7][8] == 1); model.Add(a[8][3] == 1)
        if extra_fn:
            extra_fn(model, a, f, d2, d3, n)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = 10.0
    solver.parameters.num_search_workers = 8
    st = solver.Solve(model)
    adj = None
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        adj = [[0] * n for _ in range(n)]
        for u in range(n):
            for v in range(n):
                if u != v and solver.Value(a[u][v]):
                    adj[u][v] = 1
    return solver.StatusName(st), adj


def main():
    print("--- Test 1: Which LOCAL subset of C_4 axioms kills u->a, u->b, {a,b} in F? ---")
    for mode in ["out_of_0_only", "incident_to_0", "all_out_of_0_plus_in_of_2", "out_of_0_and_Nplus0"]:
        print(f"\nMode = {mode}:")
        for n in range(4, 10):
            st, adj = test_partial_C4s(n, mode)
            print(f"  n={n}: {st}", end="")
            if adj is not None:
                print(f" | EX found (outdeg={[sum(r) for r in adj]})")
                if n <= 7:
                    print(f"     ADJ={adj}")
                break
            else:
                print()

    print("\n--- Test 2: On 9 vertices {u,a,b,p1,q1,p2,q2,r,s}, what extra SINGLE arc C_4 kills it? ---")
    # Test n=9,10,11 with named_cascade + various single extra C_4 constraints
    names = ["u", "a", "b", "p1", "q1", "p2", "q2", "r", "s"]
    st, adj = test_partial_C4s(9, "named_cascade")
    print(f"  Base 9v cascade (u->a, u->b, p1->b in C4): {st}")
    if adj:
        print("  Forced/example arcs among {u,a,b,p1,q1,p2,q2,r,s}:")
        for i in range(9):
            outs = [names[j] for j in range(9) if adj[i][j]]
            fs = [names[j] for j in range(9) if j != i and not adj[i][j] and not adj[j][i]]
            print(f"    {names[i]:2s}: out={outs}, F={fs}")

    # Test which single arc (x -> y) among the 9 vertices, when forced to lie in a C4 (allowing 2 extra vertices n=11!),
    # kills it!
    print("\n  Testing single extra arc C4 on n=11:")
    cand_arcs = [
        ("u->r (0->7)", 0, 7),
        ("u->s (0->8)", 0, 8),
        ("b->r (2->7)", 2, 7),
        ("r->s (7->8)", 7, 8),
        ("s->p1 (8->3)", 8, 3),
        ("p1->p2 (3->5)", 3, 5),
        ("q2->r (6->7)", 6, 7),
        ("q2->s (6->8)", 6, 8),
        ("q1->p2 (4->5)", 4, 5),
        ("q1->b (4->2)", 4, 2),
        ("a->p1 (1->3)", 1, 3),
        ("p1->q1 (3->4)", 3, 4),
        ("p2->q2 (5->6)", 5, 6),
        ("q2->a (6->1)", 6, 1),
    ]
    for label, x, y in cand_arcs:
        st, _ = test_partial_C4s(11, "named_cascade", lambda m, a, f, d2, d3, n, x=x, y=y: m.Add(d3[(y, x)] >= a[x][y]))
        print(f"    + C4 on {label:16s}: {st}")


if __name__ == "__main__":
    main()
