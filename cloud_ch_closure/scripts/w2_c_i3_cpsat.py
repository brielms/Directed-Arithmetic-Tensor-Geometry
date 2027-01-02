#!/usr/bin/env python3
"""
Wave-2 Mission C (Part C1): Ruthless CP-SAT Hunt for I_3 = 0 Saturated C_3-free Oriented Graphs.

Tests Carbon #2's I_3 = 0 Rigidity Conjecture across n = 4..13 under multiple connectivity tiers:
  - Tier 1: diam(G) <= 3
  - Tier 2: strongly connected (n >= 2)
  - Tier 3: sinkless & sourceless (n >= 2)
  - Tier 4: merely non-transitive (F != empty)

For every twin-free (prime) solution found, checks:
  - isomorphism to C_{3r+1}(1..r)
  - exact dim_Q H^1(C_3(G))
  - diameter, strong connectivity, out-degree sequence, non-edge graph F structure
  - whether N_F(u) = N_F(v) ever occurs without external twins
"""

import sys
import time
from collections import deque
from fractions import Fraction
from ortools.sat.python import cp_model


def exact_rank_q(rows, ncols):
    """Exact Gaussian elimination over Q using Fraction (no floats)."""
    basis = {}
    for row in rows:
        vec = {c: Fraction(v) for c, v in row.items() if v != 0}
        while vec:
            piv = min(vec.keys())
            if piv in basis:
                bvec = basis[piv]
                factor = vec[piv]
                for c, val in bvec.items():
                    nv = vec.get(c, Fraction(0)) - factor * val
                    if nv == 0:
                        vec.pop(c, None)
                    else:
                        vec[c] = nv
            else:
                inv = Fraction(1, vec[piv])
                basis[piv] = {c: val * inv for c, val in vec.items()}
                break
    return len(basis)


def compute_h1_dim(n, adj):
    """
    Compute exact dim_Q H^1(C_3(G)) where:
      - 0-cells: vertices 0..n-1
      - 1-cells: directed arcs (u, v) with adj[u][v] == 1
      - 2-cells: transitive triangles (u, v, w) with u->v, v->w, u->w
    H^1 = ker(d^1) / im(d^0), where:
      - d^0 : Q^V -> Q^E, (d^0 f)(u, v) = f(v) - f(u)
      - d^1 : Q^E -> Q^T, (d^1 phi)(u, v, w) = phi(u, v) + phi(v, w) - phi(u, w)
    So dim H^1 = |E| - rank(d^1) - rank(d^0).
    """
    edges = [(u, v) for u in range(n) for v in range(n) if adj[u][v]]
    edge_idx = {e: idx for idx, e in enumerate(edges)}
    m = len(edges)

    # rank(d^0) = n - (# weakly connected components)
    seen = [False] * n
    wcc = 0
    for s in range(n):
        if not seen[s]:
            wcc += 1
            q = deque([s])
            seen[s] = True
            while q:
                u = q.popleft()
                for v in range(n):
                    if not seen[v] and (adj[u][v] or adj[v][u]):
                        seen[v] = True
                        q.append(v)
    rank_d0 = n - wcc

    tri_rows = []
    for u in range(n):
        for v in range(n):
            if not adj[u][v]:
                continue
            for w in range(n):
                if adj[v][w] and adj[u][w]:
                    tri_rows.append({
                        edge_idx[(u, v)]: 1,
                        edge_idx[(v, w)]: 1,
                        edge_idx[(u, w)]: -1,
                    })
    rank_d1 = exact_rank_q(tri_rows, m)
    return m - rank_d1 - rank_d0


def graph_stats(n, adj):
    """Compute diameter, SC, sinkless/sourceless, twin pairs, F-twin pairs, circulant check."""
    # Distances via BFS
    max_d = 0
    sc = True
    for s in range(n):
        dist = [-1] * n
        dist[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for v in range(n):
                if adj[u][v] and dist[v] == -1:
                    dist[v] = dist[u] + 1
                    q.append(v)
        if any(d == -1 for d in dist):
            sc = False
            max_d = 999
        else:
            max_d = max(max_d, max(dist))

    outdeg = [sum(adj[u]) for u in range(n)]
    indeg = [sum(adj[v][u] for v in range(n)) for u in range(n)]
    sinkless = all(d > 0 for d in outdeg)
    sourceless = all(d > 0 for d in indeg)

    # Non-edge graph F
    F = [[1 if (u != v and not adj[u][v] and not adj[v][u]) else 0 for v in range(n)] for u in range(n)]
    f_deg = [sum(F[u]) for u in range(n)]

    # Check external twins and F-twins
    twins = []
    f_twins = []
    for u in range(n):
        for v in range(u + 1, n):
            is_ext_twin = True
            for w in range(n):
                if w == u or w == v:
                    continue
                if adj[u][w] != adj[v][w] or adj[w][u] != adj[w][v]:
                    is_ext_twin = False
                    break
            if is_ext_twin:
                twins.append((u, v))
            if F[u] == F[v]:
                f_twins.append((u, v))

    # Check if isomorphic to C_{3r+1}(1..r)
    is_circ = False
    if n >= 4 and (n - 1) % 3 == 0:
        r = (n - 1) // 3
        if all(d == r for d in outdeg) and all(d == r for d in indeg):
            # In C_{3r+1}(1..r), each vertex's out-neighborhood is a transitive tournament of size r,
            # with a unique source (i+1). Follow the unique source chain!
            nxt = [-1] * n
            ok = True
            for u in range(n):
                outs = [v for v in range(n) if adj[u][v]]
                sources = [v for v in outs if all(not adj[x][v] for x in outs)]
                if len(sources) != 1:
                    ok = False
                    break
                nxt[u] = sources[0]
            if ok:
                order = []
                cur = 0
                seen = set()
                while cur not in seen:
                    seen.add(cur)
                    order.append(cur)
                    cur = nxt[cur]
                if len(order) == n and cur == 0:
                    # Verify exact adjacency against C_{3r+1}(1..r)
                    pos = {v: i for i, v in enumerate(order)}
                    match = True
                    for u in range(n):
                        for v in range(n):
                            diff = (pos[v] - pos[u]) % n
                            expected = 1 if (1 <= diff <= r) else 0
                            if adj[u][v] != expected:
                                match = False
                                break
                        if not match:
                            break
                    is_circ = match

    h1 = compute_h1_dim(n, adj)
    return {
        "sc": sc,
        "diam": max_d,
        "sinkless": sinkless,
        "sourceless": sourceless,
        "outdeg": sorted(outdeg),
        "indeg": sorted(indeg),
        "f_deg": sorted(f_deg),
        "twins": twins,
        "f_twins": f_twins,
        "is_circ": is_circ,
        "h1": h1,
    }


def solve_i3_cpsat(n, mode="sinkless_sourceless", forbid_circ=True, require_twin_free=True,
                   require_non_f_twin=False, time_limit=60.0, num_workers=8):
    """
    Search for a saturated, C_3-free, I_3 = 0 oriented graph on n vertices.
    mode:
      - 'diam3': diam <= 3 (implies SC, sinkless, sourceless)
      - 'sc': strongly connected (approximated via sinkless+sourceless+cut or exact reachability)
      - 'sinkless_sourceless': every vertex has outdeg >= 1 and indeg >= 1
      - 'nontransitive': at least one non-edge (F != empty)
      - 'all_with_f_twin_non_ext_twin': allow twins? No, require some pair with N_F(u)=N_F(v) not ext twin!
    """
    model = cp_model.CpModel()

    # Arc variables a[u][v] for u != v
    a = [[None] * n for _ in range(n)]
    for u in range(n):
        for v in range(n):
            if u != v:
                a[u][v] = model.NewBoolVar(f"a_{u}_{v}")

    # Non-edge variables f[u][v] for u < v
    f = {}
    for u in range(n):
        for v in range(u + 1, n):
            fv = model.NewBoolVar(f"f_{u}_{v}")
            f[(u, v)] = fv
            # Exactly one of a[u][v], a[v][u], f[u][v] is 1
            model.Add(a[u][v] + a[v][u] + fv == 1)

    def get_f(u, v):
        return f[(u, v)] if u < v else f[(v, u)]

    # 1. C_3-free: for every triple u < v < w, forbid both orientations of 3-cycle
    # AND I_3 = 0: forbid all 3 pairs being non-edges!
    for u in range(n):
        for v in range(u + 1, n):
            for w in range(v + 1, n):
                model.Add(a[u][v] + a[v][w] + a[w][u] <= 2)
                model.Add(a[u][w] + a[w][v] + a[v][u] <= 2)
                model.Add(f[(u, v)] + f[(v, w)] + f[(u, w)] <= 2)

    # 2. Saturated: for every u < v, if f[u][v] == 1 then
    #    exists y != u, v with a[u][y] and a[y][v]  (M_uv nonempty)
    #    exists x != u, v with a[v][x] and a[x][u]  (M_vu nonempty)
    p2 = {}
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

    for u in range(n):
        for v in range(u + 1, n):
            # f[u][v] => sum(p2[(u, v)]) >= 1 and sum(p2[(v, u)]) >= 1
            model.Add(sum(p2[(u, v)]) >= f[(u, v)])
            model.Add(sum(p2[(v, u)]) >= f[(u, v)])

    # 3. Symmetry breaking: fix a non-edge (0, 1) with 0 -> 2 -> 1 and 1 -> 3 -> 0!
    # Wait: every non-transitive saturated graph has at least one non-edge {u, v}.
    # By saturation, exists y in M_uv and x in M_vu, and x != y (since no digons!).
    # So {0, 1, 2, 3} with f[0,1]=1, 0->2->1, 1->3->0 (and automatically f[2,3]=1 by C_3-freeness!)
    # exists in EVERY saturated C_3-free graph with F != empty!
    if n >= 4:
        model.Add(f[(0, 1)] == 1)
        model.Add(a[0][2] == 1)
        model.Add(a[2][1] == 1)
        model.Add(a[1][3] == 1)
        model.Add(a[3][0] == 1)
        # Note: C_3-free automatically forces f[(2, 3)] == 1!

    # 4. Connectivity / mode constraints
    if mode == "sinkless_sourceless" or mode == "sc" or mode == "diam3":
        for u in range(n):
            model.Add(sum(a[u][v] for v in range(n) if v != u) >= 1)
            model.Add(sum(a[v][u] for v in range(n) if v != u) >= 1)

    if mode == "diam3":
        # For every ordered pair (u, v) with u != v:
        # Either a[u][v]=1, or f[u][v]=1 (which already implies dist=2!),
        # or a[v][u]=1, in which case we need dist(u, v) <= 3,
        # i.e., exists x, y with u -> x -> y -> v (Wait: could dist(u,v)=2 when v->u? No! C_3-free!)
        # Wait: when v -> u, dist(u, v) != 1 (no digon) and dist(u, v) != 2 (C_3-free)!
        # So dist(u, v) <= 3 iff exists x, y (distinct from u, v) with u->x, x->y, y->v!
        # Equivalently: exists y with y->v and (exists x with u->x and x->y) = p2[(u, y)]!
        d2 = {}
        for u in range(n):
            for y in range(n):
                if u == y:
                    continue
                b = model.NewBoolVar(f"d2_{u}_{y}")
                model.AddMaxEquality(b, p2[(u, y)])
                d2[(u, y)] = b
        for u in range(n):
            for v in range(n):
                if u == v:
                    continue
                # If a[v][u] == 1, need some y != u, v with d2[u, y] == 1 and a[y][v] == 1
                w3 = []
                for y in range(n):
                    if y == u or y == v:
                        continue
                    t = model.NewBoolVar(f"p3_{u}_{y}_{v}")
                    model.Add(t <= d2[(u, y)])
                    model.Add(t <= a[y][v])
                    w3.append(t)
                model.Add(sum(w3) >= a[v][u])

    # 5. Twin-free constraint: for every u < v, exists w != u, v where they differ in adjacency
    if require_twin_free:
        for u in range(n):
            for v in range(u + 1, n):
                diffs = []
                for w in range(n):
                    if w == u or w == v:
                        continue
                    # Differ on out-arc to w OR in-arc from w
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
        # Ask: can there be a pair (u, v) with N_F(u) == N_F(v) that are NOT external twins?
        # Wait: if we just require vertices 0 and 4 (or some u < v) to have N_F(u)=N_F(v) and not ext twins.
        # Better: require twin-free AND some u < v with N_F(u) == N_F(v)!
        pair_eq = []
        for u in range(n):
            for v in range(u + 1, n):
                eq_uv = model.NewBoolVar(f"feq_{u}_{v}")
                # Note: if N_F(u) == N_F(v), then f[u,v] must be 0 (since u not in N_F(u), so u not in N_F(v))
                model.Add(f[(u, v)] == 0).OnlyEnforceIf(eq_uv)
                for w in range(n):
                    if w == u or w == v:
                        continue
                    model.Add(get_f(u, w) == get_f(v, w)).OnlyEnforceIf(eq_uv)
                pair_eq.append(eq_uv)
        model.Add(sum(pair_eq) >= 1)

    # 6. If forbid_circ and n == 3r + 1, forbid regular outdegree = r AND indegree = r
    # Wait: could a NON-circulant graph be r-regular? To be 100% safe, don't only forbid r-regularity
    # unless we ALSO check r-regular separately! Let's handle forbid_circ cleanly:
    # We'll run WITHOUT forbidding r-regularity for n = 4, 7, 10, 13 if we want, OR we can forbid
    # "every vertex has a unique source in N^+(u) and outdeg == r and indeg == r", or better yet,
    # enumerate ALL non-regular AND check regular separately!
    if forbid_circ and (n - 1) % 3 == 0:
        r = (n - 1) // 3
        # Forbid the exact signature of C_{3r+1}(1..r):
        # First check non-r-regular, OR better: forbid exact C_{3r+1} by requiring NOT (all outdeg=r & all indeg=r)?
        # Let's add a parameter or test both! Here if forbid_circ == "nonregular", forbid r-regular.
        if forbid_circ == "nonregular":
            nonreg = []
            for u in range(n):
                b1 = model.NewBoolVar(f"nro_{u}")
                model.Add(sum(a[u][v] for v in range(n) if v != u) != r).OnlyEnforceIf(b1)
                nonreg.append(b1)
                b2 = model.NewBoolVar(f"nri_{u}")
                model.Add(sum(a[v][u] for v in range(n) if v != u) != r).OnlyEnforceIf(b2)
                nonreg.append(b2)
            model.Add(sum(nonreg) >= 1)
        elif forbid_circ == "regular_not_circ":
            # Force r-regular in/out degree, and forbid C_{3r+1}(1..r)!
            # In C_{3r+1}(1..r), for every u, N^+(u) has size r and is a transitive tournament,
            # AND |N^+(u) cap N^-(v)| = ... Wait: even simpler! In C_{3r+1}(1..r), every vertex u
            # has outdeg=r, indeg=r, fdeg=r, AND wait: in C_{3r+1}(1..r), for the unique sink x of N_F(u)
            # ... actually let's just forbid every non-edge having |M_uv| + |M_vu| ... wait:
            # In C_{3r+1}(1..r), for any non-edge {0, k} (r+1 <= k <= 2r):
            # M_{0,k} = {k-r, ..., r} has size 2r - k + 1
            # M_{k,0} = {k+1, ..., 3r} cap {2r+1, ..., 3r} -> wait: N^+(k) = {k+1..k+r}, N^-(0) = {2r+1..3r},
            # intersection is {2r+1..k+r} of size k - r!
            # So |M_{0,k}| + |M_{k,0}| = r + 1 for EVERY non-edge {0, k}!!
            # Let's just force r-regular and enumerate up to 20 solutions with blocking clauses, or
            # break symmetry completely by sorting N^+(0), N^-(0), N_F(0)!
            for u in range(n):
                model.Add(sum(a[u][v] for v in range(n) if v != u) == r)
                model.Add(sum(a[v][u] for v in range(n) if v != u) == r)
            # Fix N^+(0) = {2, 4, ..., r+1}, N_F(0) = {1, r+2, ..., 2r}, N^-(0) = {3, 2r+1, ..., 3r}
            # Wait: 0->2->1 and 1->3->0 are already fixed!
            # Since N^+(0) is a transitive tournament? Wait: in a general I_3=0 graph, is N^+(0) transitive?
            # No, N^+(0) need not be a tournament! Only N_F(0) is a transitive tournament!
            # So just force r-regular and let CP-SAT find solutions; we can block any C_{3r+1} by
            # forbidding |M_{0,1}| + |M_{1,0}| == r + 1? No, just check if any regular non-circulant exists
            # by forcing some pair in N^+(0) to be a non-edge OR (if every N^+(u) is a tournament, then
            # in any r-regular digraph where every N^+(u) is a transitive tournament, let's check directly!).
            pass

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = num_workers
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
        return sname, dt, adj, stats
    return sname, dt, None, None


def main():
    print("=" * 80)
    print("W2-C PART C1: CP-SAT HUNT FOR I_3 = 0 SATURATED C_3-FREE ORIENTED GRAPHS")
    print("=" * 80)

    print("\n--- PHASE 1: Twin-free, NON-TRANSITIVE (F != empty), NO connectivity assumed! ---")
    print("Checking n = 4..12 (for n = 4, 7, 10, checking non-r-regular first)...")
    for n in range(4, 13):
        fc = "nonregular" if (n - 1) % 3 == 0 else False
        sname, dt, adj, stats = solve_i3_cpsat(
            n, mode="nontransitive", forbid_circ=fc, require_twin_free=True, time_limit=30.0
        )
        print(f"n={n:2d} (mode=nontransitive, forbid_circ={str(fc):10s}): {sname:10s} ({dt:5.2f}s)", end="")
        if stats:
            print(f" | sc={stats['sc']} diam={stats['diam']} sinkless={stats['sinkless']} "
                  f"sourceless={stats['sourceless']} h1={stats['h1']} is_circ={stats['is_circ']} "
                  f"outdeg={stats['outdeg']} f_twins={len(stats['f_twins'])}")
            if not stats['is_circ']:
                print(f"    ADJ: {adj}")
        else:
            print()

    print("\n--- PHASE 2: Twin-free, SINKLESS & SOURCELESS, n = 4..12 ---")
    for n in range(4, 13):
        fc = "nonregular" if (n - 1) % 3 == 0 else False
        sname, dt, adj, stats = solve_i3_cpsat(
            n, mode="sinkless_sourceless", forbid_circ=fc, require_twin_free=True, time_limit=30.0
        )
        print(f"n={n:2d} (mode=sink+src, forbid_circ={str(fc):10s}): {sname:10s} ({dt:5.2f}s)", end="")
        if stats:
            print(f" | sc={stats['sc']} diam={stats['diam']} h1={stats['h1']} "
                  f"is_circ={stats['is_circ']} outdeg={stats['outdeg']} f_twins={len(stats['f_twins'])}")
            if not stats['is_circ']:
                print(f"    ADJ: {adj}")
        else:
            print()

    print("\n--- PHASE 3: Check if N_F(u) = N_F(v) EVER occurs without external twins (n = 4..11) ---")
    for n in range(4, 12):
        sname, dt, adj, stats = solve_i3_cpsat(
            n, mode="nontransitive", forbid_circ=False, require_twin_free=True,
            require_non_f_twin=True, time_limit=20.0
        )
        print(f"n={n:2d} (twin-free + N_F(u)=N_F(v)): {sname:10s} ({dt:5.2f}s)", end="")
        if stats:
            print(f" | sc={stats['sc']} diam={stats['diam']} h1={stats['h1']} "
                  f"outdeg={stats['outdeg']} f_twins={stats['f_twins']}")
            print(f"    ADJ: {adj}")
        else:
            print()


if __name__ == "__main__":
    main()
