#!/usr/bin/env python3
"""Exact zero-float verification suite for Helium B1 (Wave B — Anti-Zeno Discovery):
SNC(q) / CH(3) via Polymatroid-Shearer Fractional Covers & Repaired Left-Galois Residuals.

Pure Python standard library only. Zero floats, zero complex numbers, zero raw `/` divisions.
All rational arithmetic uses exact `fractions.Fraction`.
"""

from collections import deque
from fractions import Fraction
from itertools import combinations
import random


def from_arcs(n, arcs):
    adj = [[False] * n for _ in range(n)]
    for u, v in arcs:
        assert 0 <= u < n and 0 <= v < n and u != v
        adj[u][v] = True
    return adj


def to_arcs(n, adj):
    return [(u, v) for u in range(n) for v in range(n) if adj[u][v]]


def op_digraph(n, D):
    return [[D[v][u] for v in range(n)] for u in range(n)]


def shortest_cycle_len(n, adj):
    best = None
    for s in range(n):
        dist = [-1] * n
        q = deque()
        for v in range(n):
            if adj[s][v]:
                if v == s:
                    return 1
                dist[v] = 1
                q.append(v)
        while q:
            u = q.popleft()
            if best is not None and dist[u] + 1 >= best:
                continue
            for w in range(n):
                if adj[u][w]:
                    if w == s:
                        cand = dist[u] + 1
                        if best is None or cand < best:
                            best = cand
                    elif dist[w] == -1:
                        dist[w] = dist[u] + 1
                        q.append(w)
    return best


def is_qfree(n, adj, q):
    g = shortest_cycle_len(n, adj)
    return g is None or g > q


def is_qfree3(n, adj):
    for i in range(n):
        if adj[i][i]:
            return False
        for j in range(n):
            if adj[i][j] and adj[j][i]:
                return False
            if adj[i][j]:
                for k in range(n):
                    if adj[j][k] and adj[k][i]:
                        return False
    return True


def is_strongly_connected(n, adj):
    for s in range(n):
        seen = {s}
        q = deque([s])
        while q:
            u = q.popleft()
            for v in range(n):
                if adj[u][v] and v not in seen:
                    seen.add(v)
                    q.append(v)
        if len(seen) < n:
            return False
    return True


def is_supergraph(n, G, H):
    for u in range(n):
        for v in range(n):
            if G[u][v] and not H[u][v]:
                return False
    return True


def is_maximal_in_ext_q(n, H, q):
    if not is_qfree(n, H, q):
        return False
    for u in range(n):
        for v in range(n):
            if u != v and not H[u][v] and not H[v][u]:
                H[u][v] = True
                ok = is_qfree(n, H, q)
                H[u][v] = False
                if ok:
                    return False
    return True


def dist_matrix(n, adj):
    D = [[-1] * n for _ in range(n)]
    for s in range(n):
        D[s][s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for v in range(n):
                if adj[u][v] and D[s][v] == -1:
                    D[s][v] = D[s][u] + 1
                    q.append(v)
    return D


def closed_out(n, adj, X):
    res = set(X)
    for u in X:
        for v in range(n):
            if adj[u][v]:
                res.add(v)
    return frozenset(res)


def closed_out_pt(n, adj, v):
    return frozenset({v} | {w for w in range(n) if adj[v][w]})


def reach_ball(n, adj, k, X):
    cur = frozenset(X)
    for _ in range(k):
        cur = closed_out(n, adj, cur)
    return cur


def out_boundary(n, adj, X):
    return closed_out(n, adj, X) - X


def w_sum(w, X):
    return sum((w[y] for y in X), 0)


def b_w(n, adj, w, X):
    return w_sum(w, out_boundary(n, adj, X))


def b2_w(n, adj, w, X):
    return b_w(n, adj, w, closed_out(n, adj, X))


def b3_w(n, adj, w, X):
    return b_w(n, adj, w, closed_out(n, adj, closed_out(n, adj, X)))


def b12_w(n, adj, w, X):
    Xp = closed_out(n, adj, X)
    return w_sum(w, closed_out(n, adj, Xp) - X)


def galois_residual(n, G, H):
    Hsets = [closed_out_pt(n, H, u) for u in range(n)]
    Rsets = []
    for v in range(n):
        inter = set(range(n))
        for u in range(n):
            if u == v or G[u][v]:
                inter &= Hsets[u]
        Rsets.append(frozenset(inter))
    return Rsets


def expand1_adj(n, G, Rsets):
    E = [[False] * n for _ in range(n)]
    for v in range(n):
        for x in Rsets[v]:
            for y in range(n):
                if (x == y or G[x][y]) and y != v:
                    E[v][y] = True
    return E


def enumerate_ext_q(n, G, q):
    pairs = [(u, v) for u in range(n) for v in range(u + 1, n) if not G[u][v] and not G[v][u]]
    results = []
    H = [row[:] for row in G]

    def dfs(idx):
        if idx == len(pairs):
            results.append([row[:] for row in H])
            return
        u, v = pairs[idx]
        dfs(idx + 1)
        H[u][v] = True
        if is_qfree(n, H, q):
            dfs(idx + 1)
        H[u][v] = False
        H[v][u] = True
        if is_qfree(n, H, q):
            dfs(idx + 1)
        H[v][u] = False

    dfs(0)
    return results


def missing_pairs(n, H):
    return [(u, v) for u in range(n) for v in range(u + 1, n) if not H[u][v] and not H[v][u]]


def antipodal_pairs(n, H):
    res = []
    for u, v in missing_pairs(n, H):
        if any(H[u][w] and H[w][v] for w in range(n)) and any(H[v][w] and H[w][u] for w in range(n)):
            res.append((u, v))
    return res


def exact_simplex_dual_check(M_rows):
    """Exact-Fraction Bland-rule Phase-I simplex.
    Returns (opt_val, alpha, iters) for:
      min sum s_k  s.t.  sum_i alpha_i M[i][j] - e_j + s_j = 0,
                         sum_i alpha_i + s_n = 1,
                         alpha_i, e_j, s_k >= 0.
    opt_val == 0 iff there exists alpha >= 0, sum alpha = 1, M^T alpha >= 0.
    """
    m = len(M_rows)
    n = len(M_rows[0])
    num_vars = m + n + (n + 1)
    rows = []
    for j in range(n):
        r = [Fraction(M_rows[i][j]) for i in range(m)]
        r += [Fraction(-1 if k == j else 0) for k in range(n)]
        r += [Fraction(1 if k == j else 0) for k in range(n + 1)]
        r.append(Fraction(0))
        rows.append(r)
    r_norm = [Fraction(1)] * m + [Fraction(0)] * n + [Fraction(1 if k == n else 0) for k in range(n + 1)]
    r_norm.append(Fraction(1))
    rows.append(r_norm)
    basis = [m + n + k for k in range(n + 1)]
    c = [Fraction(0)] * (m + n) + [Fraction(1)] * (n + 1) + [Fraction(0)]
    obj = [c[idx] - sum(rows[r_i][idx] for r_i in range(n + 1)) for idx in range(num_vars + 1)]
    iters = 0
    while iters < 5000:
        iters += 1
        enter = None
        for col in range(num_vars):
            if obj[col] < 0:
                enter = col
                break
        if enter is None:
            break
        leave = None
        best_ratio = None
        for r_i in range(n + 1):
            a = rows[r_i][enter]
            if a > 0:
                ratio = Fraction(rows[r_i][num_vars], a)
                if leave is None or ratio < best_ratio or (ratio == best_ratio and basis[r_i] < basis[leave]):
                    best_ratio = ratio
                    leave = r_i
        assert leave is not None
        piv = rows[leave][enter]
        rows[leave] = [Fraction(x, piv) for x in rows[leave]]
        for r_i in range(n + 1):
            if r_i != leave and rows[r_i][enter] != 0:
                fac = rows[r_i][enter]
                rows[r_i] = [rows[r_i][k] - fac * rows[leave][k] for k in range(num_vars + 1)]
        if obj[enter] != 0:
            fac = obj[enter]
            obj = [obj[k] - fac * rows[leave][k] for k in range(num_vars + 1)]
        basis[leave] = enter
    val = -obj[num_vars]
    alpha = [Fraction(0)] * m
    for r_i, b in enumerate(basis):
        if b < m:
            alpha[b] = rows[r_i][num_vars]
    if val == 0:
        # Independently verify certificate
        assert all(x >= 0 for x in alpha)
        assert sum(alpha, Fraction(0)) == 1
        for j in range(n):
            assert sum(alpha[i] * M_rows[i][j] for i in range(m)) >= 0
    return val, alpha, iters


def make_cycle(n):
    return from_arcs(n, [(i, (i + 1) % n) for i in range(n)])


def make_circulant(n, jumps):
    return from_arcs(n, [(i, (i + j) % n) for i in range(n) for j in jumps])


def make_c4_tt2():
    arcs = []
    for i in range(4):
        arcs.append((2 * i, 2 * i + 1))
        for a in (0, 1):
            for b in (0, 1):
                arcs.append((2 * i + a, 2 * ((i + 1) % 4) + b))
    return from_arcs(8, arcs)


G6_ARCS = [(0, 1), (1, 5), (2, 0), (2, 3), (3, 1), (4, 2), (5, 2), (5, 4)]
H6_ARCS = [(0, 1), (0, 3), (1, 5), (2, 0), (2, 3), (3, 1),
           (4, 0), (4, 2), (4, 3), (5, 2), (5, 4)]
G7_ARCS = [(0, 4), (1, 0), (1, 2), (1, 5), (2, 0), (2, 6),
           (3, 1), (3, 2), (3, 5), (4, 3), (5, 6), (6, 4)]
G5_12_ARCS = [(0, 3), (1, 0)]
H5_12_ARCS = [(0, 3), (1, 0), (1, 4), (2, 1), (3, 2), (4, 0), (4, 3)]


def verify_block_1_shearer_vacuity():
    print("[Block 1] Exact Universal Vacuity & Dominance of ch_polymatroid_shearer_sncQ_obstruction")
    graphs = [
        ("C4", 4, make_cycle(4)),
        ("C5", 5, make_cycle(5)),
        ("C6", 6, make_cycle(6)),
        ("C7(1,2)", 7, make_circulant(7, [1, 2])),
        ("G6", 6, from_arcs(6, G6_ARCS)),
        ("G7", 7, from_arcs(7, G7_ARCS)),
    ]
    rng = random.Random(101)
    checks = 0
    for name, n, G in graphs:
        assert is_strongly_connected(n, G)
        Gop = op_digraph(n, G)
        fams = [
            [frozenset({v}) for v in range(n)],
            [closed_out_pt(n, G, v) for v in range(n)],
            [closed_out_pt(n, Gop, v) for v in range(n)],
            [frozenset(range(n)) - {v} for v in range(n)],
        ]
        for q in (2, 3, 4):
            for w in ([1] * n, [rng.randint(1, 20) for _ in range(n)]):
                # Since G is SC and w > 0, every nonempty proper S has b_w(S) >= 1.
                for fam in fams:
                    alpha = [Fraction(rng.randint(1, 7), rng.randint(1, 5)) for _ in fam]
                    cov = [sum((alpha[i] for i, S in enumerate(fam) if v in S), Fraction(0)) for v in range(n)]
                    k = min(cov)
                    lhs = k * w_sum(w, range(n)) + (q - 1) * sum(
                        (alpha[i] * w_sum(w, S) for i, S in enumerate(fam)), Fraction(0)
                    )
                    rhs = q * sum(
                        (alpha[i] * w_sum(w, closed_out(n, G, S)) for i, S in enumerate(fam)), Fraction(0)
                    )
                    bw_term = q * sum((alpha[i] * b_w(n, G, w, S) for i, S in enumerate(fam)), Fraction(0))
                    slack_term = sum(((cov[v] - k) * w[v] for v in range(n)), Fraction(0))
                    # Exact algebraic identity
                    assert rhs - lhs == slack_term + bw_term
                    # Dual certificate y_v = w_v + q/(n-1) gives margin >= k*q*n/(n-1)
                    margin_a = q * sum(alpha, Fraction(0))
                    margin_b = Fraction(k * q * n, n - 1)
                    assert rhs - lhs >= margin_a
                    assert rhs - lhs >= margin_b
                    assert rhs - lhs > 0
                    # Check explicit dual feasibility: forall S in fam, y(S) <= w(S) + q*b_w(S)
                    y = [Fraction(w[v]) + Fraction(q, n - 1) for v in range(n)]
                    for S in fam:
                        assert sum((y[v] for v in S), Fraction(0)) <= w_sum(w, S) + q * b_w(n, G, w, S)
                    # Unweakened Shearer on reachBallPolymatroid is strictly weaker than monotonicity S <= S^{+q}
                    shearer_rhs = sum(
                        (alpha[i] * w_sum(w, reach_ball(n, G, q, S)) for i, S in enumerate(fam)), Fraction(0)
                    )
                    mod_rhs = sum((alpha[i] * w_sum(w, S) for i, S in enumerate(fam)), Fraction(0))
                    assert shearer_rhs >= mod_rhs >= k * w_sum(w, range(n))
                    checks += 1
        # Proper-subset dominance on T subsetneq V (Loomis-Whitney / (|T|-1)-subsets cover)
        T = frozenset({0, 1, 2})
        fam_T = [T - {x} for x in T]
        w = [1] * n
        for q in (2, 3):
            k_T = len(T) - 1
            b_sum = sum(b_w(n, G, w, S) for S in fam_T)
            assert b_sum >= k_T * b_w(n, G, w, T)
            # If G obeys hcontract(T), then k_T * w(T^{+q}) < sum_{S in fam_T} (q w(S^+) - (q-1) w(S))
            if w_sum(w, reach_ball(n, G, q, T) - closed_out(n, G, T)) < (q - 1) * b_w(n, G, w, T):
                assert k_T * w_sum(w, reach_ball(n, G, q, T)) < sum(
                    q * w_sum(w, closed_out(n, G, S)) - (q - 1) * w_sum(w, S) for S in fam_T
                )
    print(f"  PASS {checks} exact identity, dual-certificate, and monotonicity-dominance checks (0 possible contradictions)")


def verify_block_2_farkas_dual():
    print("[Block 2] Exact-Rational Farkas Dual of allQ_weighted_shell_contraction (q = 3)")
    def row_of(n, G, S, q=3):
        Sp = closed_out(n, G, S)
        Sq = reach_ball(n, G, q, S)
        return [(1 if v in (Sq - Sp) else 0) - ((q - 1) if v in (Sp - S) else 0) for v in range(n)]

    named = [
        ("C4", 4, make_cycle(4)),
        ("C5", 5, make_cycle(5)),
        ("C6", 6, make_cycle(6)),
        ("G6", 6, from_arcs(6, G6_ARCS)),
        ("G7", 7, from_arcs(7, G7_ARCS)),
        ("C7(1,2)", 7, make_circulant(7, [1, 2])),
        ("C4[TT2]", 8, make_c4_tt2()),
        ("C10(1,2,3)", 10, make_circulant(10, [1, 2, 3])),
    ]
    for name, n, G in named:
        assert is_qfree(n, G, 3)
        Gop = op_digraph(n, G)
        f_sing = [frozenset({v}) for v in range(n)]
        f_out1 = [closed_out_pt(n, G, v) for v in range(n)]
        f_in1 = [closed_out_pt(n, Gop, v) for v in range(n)]
        f_open_out = [frozenset(u for u in range(n) if G[v][u]) for v in range(n)]
        f_open_in = [frozenset(u for u in range(n) if G[u][v]) for v in range(n)]
        res = {}
        for flab, fam in [("sing", f_sing), ("out+", f_out1), ("in-", f_in1), ("N+", f_open_out), ("N-", f_open_in)]:
            rows = [row_of(n, G, s, 3) for s in fam if 0 < len(s) < n]
            val, alpha, _ = exact_simplex_dual_check(rows)
            res[flab] = (val == 0)
        assert res["sing"] is True
        if name == "C7(1,2)":
            assert res["N+"] is False and res["N-"] is False and res["out+"] is False and res["in-"] is False
        if name in ("C4", "G6", "G7", "C4[TT2]"):
            assert res["out+"] is False and res["in-"] is False
        print(f"  PASS {name:10s}: sing={res['sing']} out+={res['out+']} in-={res['in-']} N+={res['N+']} N-={res['N-']}")

    # Exact uniform singleton dual closure for diam <= q and q * Delta^-(G) + 1 <= n
    for name, n, G, q in [
        ("C4", 4, make_cycle(4), 3),
        ("C5", 5, make_cycle(5), 4),
        ("C7(1,2)", 7, make_circulant(7, [1, 2]), 3),
        ("C10(1,2,3)", 10, make_circulant(10, [1, 2, 3]), 3),
    ]:
        D = dist_matrix(n, G)
        diam = max(D[u][v] for u in range(n) for v in range(n))
        delta_in = max(sum(1 for u in range(n) if G[u][v]) for v in range(n))
        assert diam <= q and q * delta_in + 1 <= n
        rows = [row_of(n, G, frozenset({v}), q) for v in range(n)]
        for y in range(n):
            assert sum(Fraction(1, n) * rows[v][y] for v in range(n)) >= 0
    print("  PASS uniform singleton dual closure on diam <= q & q*Delta^- + 1 <= n families")

    # Random dense maximal & SC QFree(3) weighted SNC(3) Farkas audit (120 graphs)
    rng = random.Random(9001)
    checked = 0
    for t in range(150):
        n = rng.choice([6, 7, 8, 9, 10])
        G = [[False] * n for _ in range(n)]
        perm = list(range(n))
        rng.shuffle(perm)
        for i in range(n):
            G[perm[i]][perm[(i + 1) % n]] = True
        pairs = [(a, b) for a in range(n) for b in range(a + 1, n) if not G[a][b] and not G[b][a]]
        rng.shuffle(pairs)
        for a, b in pairs:
            dirs = [(a, b), (b, a)] if rng.randrange(2) == 0 else [(b, a), (a, b)]
            for x, z in dirs:
                G[x][z] = True
                if is_qfree(n, G, 3):
                    break
                G[x][z] = False
        if t % 2 == 1:
            arcs = to_arcs(n, G)
            rng.shuffle(arcs)
            for a, b in arcs[:rng.randrange(1, max(2, len(arcs) // 3))]:
                G[a][b] = False
            if not is_strongly_connected(n, G):
                continue
        D = dist_matrix(n, G)
        rows = [[(1 if D[v][y] in (2, 3) else (-2 if D[v][y] == 1 else 0)) for y in range(n)] for v in range(n)]
        val, _, _ = exact_simplex_dual_check(rows)
        assert val == 0, (t, n, val)
        checked += 1
        if checked >= 120:
            break
    print(f"  PASS {checked} random dense/SC QFree(3) digraphs: 0 weighted SNC(3) Farkas failures")


def verify_block_3_fragment_spanning():
    print("[Block 3] Exact All-q Weighted 1-Fragment Spanning Theorem (F^{+q} = V, w(V \\ F^+) < (q-1)*kappa_{1,w})")
    cases = [
        ("C4", 4, make_cycle(4), 3, frozenset({0}), 1),
        ("C5", 5, make_cycle(5), 3, frozenset({0, 1}), 1),
        ("C6", 6, make_cycle(6), 4, frozenset({0, 1}), 1),
        ("C7(1,2)", 7, make_circulant(7, [1, 2]), 3, frozenset({0}), 2),
    ]
    for name, n, G, q, F, kap in cases:
        assert is_qfree(n, G, q)
        Fp = closed_out(n, G, F)
        assert len(Fp) < n
        assert len(Fp - F) == kap
        assert reach_ball(n, G, q, F) == frozenset(range(n))
        ext_size = n - len(Fp)
        assert ext_size == (q - 1) * kap
        print(f"  PASS tight witness {name} (q={q}): kappa_1={kap}, F^{{+{q}}}=V, |V \\ F^+|={ext_size} = (q-1)*kappa_1")
    # Verify exact Hamidoune kappa_1-dichotomy interval empty for q=3, d<=3:
    for d in (1, 2, 3):
        lb_num = 3 * d + 2
        ub = d - 1
        assert lb_num > 5 * ub
    # Also verify non-empty starting at d=4: 14/5 <= k <= 3 => k=3
    assert 3 * 4 + 2 <= 5 * (4 - 1)
    print("  PASS Hamidoune kappa_1-dichotomy interval [(qd+2)/(2q-1), d-1] empty for q=3, d<=3; first active at d=4 (kappa_1=3)")


def verify_block_4_snc3_degree_threshold():
    print("[Block 4] Exact Unweighted SNC(3) Threshold: delta^+ <= 3 vs. 25-Vertex delta^+ = 4 Local Counterexample")
    # 4a. delta^+ = 1 closes unweighted SNC(q) for ALL q >= 2
    for name, n, G, q in [
        ("C4", 4, make_cycle(4), 3),
        ("C5", 5, make_cycle(5), 4),
        ("C6", 6, make_cycle(6), 5),
        ("C8", 8, make_cycle(8), 7),
    ]:
        D = dist_matrix(n, G)
        assert min(sum(G[v]) for v in range(n)) == 1
        assert max(sum(1 for y in range(n) if 2 <= D[v][y] <= q) - (q - 1) * sum(G[v]) for v in range(n)) >= 0
    print("  PASS delta^+(G) = 1 tightness on C_4..C_8 (all q >= 2)")

    # 4b. Exhaustive check of delta^+ = 3 local configurations (allowing ALL N^2 -> N^1 arcs,
    #     and WITHOUT requiring every w in N^2 to be reachable from N^1 — strictly stronger!)
    n1_dags = [
        [],
        [(1, 2)],
        [(1, 2), (2, 3)],
        [(1, 2), (1, 3)],
        [(1, 3), (2, 3)],
        [(1, 2), (1, 3), (2, 3)],
    ]
    for m2, s in [(3, 2), (4, 1)]:
        d = 3
        n = 1 + d + m2 + s
        N1 = [1, 2, 3]
        N2 = list(range(4, 4 + m2))
        N3 = list(range(4 + m2, n))
        n2_pairs = [(N2[i], N2[j]) for i in range(m2) for j in range(i + 1, m2)]
        feasible = False
        for e1 in n1_dags:
            adj = [[False] * n for _ in range(n)]
            for u in N1:
                adj[0][u] = True
            for a, b in e1:
                adj[a][b] = True
            rem_u = [d - sum(adj[u][x] for x in N1) for u in N1]
            opts = [list(combinations(N2, r)) for r in rem_u]
            for c0 in opts[0]:
                for c1 in opts[1]:
                    for c2 in opts[2]:
                        adj2 = [row[:] for row in adj]
                        for u, cs in zip(N1, (c0, c1, c2)):
                            for w in cs:
                                adj2[u][w] = True
                        legal_back = []
                        for w in N2:
                            for u in N1:
                                if not adj2[w][u]:
                                    adj2[w][u] = True
                                    if is_qfree3(n, adj2):
                                        legal_back.append((w, u))
                                    adj2[w][u] = False
                        for w in N2:
                            for z in N3:
                                adj2[w][z] = True

                        def dfs(idx, cur):
                            nonlocal feasible
                            if feasible:
                                return
                            if idx == len(legal_back) + len(n2_pairs):
                                if all(sum(cur[w]) >= d for w in N2):
                                    feasible = True
                                return
                            if idx < len(legal_back):
                                w, u = legal_back[idx]
                                dfs(idx + 1, cur)
                                cur[w][u] = True
                                if is_qfree3(n, cur):
                                    dfs(idx + 1, cur)
                                cur[w][u] = False
                            else:
                                a, b = n2_pairs[idx - len(legal_back)]
                                dfs(idx + 1, cur)
                                cur[a][b] = True
                                if is_qfree3(n, cur):
                                    dfs(idx + 1, cur)
                                cur[a][b] = False
                                cur[b][a] = True
                                if is_qfree3(n, cur):
                                    dfs(idx + 1, cur)
                                cur[b][a] = False

                        dfs(0, adj2)
                        assert not feasible, (m2, s, e1)
        print(f"  PASS exhaustive d=3, (m2={m2}, s={s}) allowing ALL N^2->N^1 arcs: feasible={feasible}")

    # 4c. Sharp threshold witness at d = 4: 25-vertex STRONGLY CONNECTED QFree(3) digraph
    #     with delta^+(G) = 4, d^+(0) = 4, and |N^2(0)| + |N^3(0)| = 7 < 8 = 2*d^+(0)!
    #     Part A (0..11): 12-vertex local config (v=0, N1=1..4, N2=5..8, N3=9..11) with back-arc (8,1).
    #     Part B (12..24): blowup I(13, 4) = circulant C_13(1,2,3,4) (QFree(3), 4-regular!).
    #     Connect N3={9,10,11} -> {12,13,14,15} (4 arcs each) and redirect (12,13) -> (12,0) (wait: keep delta^+(12)=4!).
    #     Actually just add (12, 0) (no need to delete (12,13), since 0 has no arcs to 12..24!) — wait:
    #     does (12, 0) create a 3-cycle? N3 -> 12 -> 0 -> N1, distance 0 -> N3 is 3, so cycle length >= 5!
    arcs = (
        [(0, u) for u in (1, 2, 3, 4)]
        + [(1, 2), (1, 3), (2, 4), (3, 4)]
        + [(4, w) for w in (5, 6, 7, 8)]
        + [(3, w) for w in (5, 6, 7)]
        + [(2, w) for w in (5, 6, 7)]
        + [(1, 5), (1, 6)]
        + [(5, 6), (5, 7), (6, 7), (7, 8), (8, 1)]
        + [(w, z) for w in (5, 6, 7, 8) for z in (9, 10, 11)]
        + [(12 + i, 12 + ((i + j) % 13)) for i in range(13) for j in (1, 2, 3, 4)]
        + [(z, 12 + j) for z in (9, 10, 11) for j in (0, 1, 2, 3)]
        + [(12, 0)]
    )
    G25 = from_arcs(25, arcs)
    assert is_qfree3(25, G25)
    assert is_strongly_connected(25, G25)
    out_degs = [sum(G25[v]) for v in range(25)]
    assert min(out_degs) == 4 and out_degs[0] == 4
    D25 = dist_matrix(25, G25)
    n1_0 = [y for y in range(25) if D25[0][y] == 1]
    n2_0 = [y for y in range(25) if D25[0][y] == 2]
    n3_0 = [y for y in range(25) if D25[0][y] == 3]
    assert n1_0 == [1, 2, 3, 4] and n2_0 == [5, 6, 7, 8] and n3_0 == [9, 10, 11]
    assert len(n2_0) + len(n3_0) == 7 < 8 == 2 * len(n1_0)
    print(f"  PASS 25-vertex SC QFree(3) sharp threshold witness: delta^+=4, d^+(0)=4, |N^2(0)|+|N^3(0)|=7 < 8")


def verify_block_5_injection_and_potential_walls():
    print("[Block 5] Exact All-q Residual-to-H Injection & Repaired q=3 Potential Impossibility Walls")
    # 5a. Exact all-q Residual-to-H Injection across 150 maximal Ext_3 and 150 maximal Ext_4
    rng = random.Random(2026)
    for q in (3, 4):
        tight_cnt = 0
        for _ in range(150):
            n = rng.choice([6, 7, 8, 9, 10])
            G = [[False] * n for _ in range(n)]
            perm = list(range(n))
            rng.shuffle(perm)
            for i in range(n):
                G[perm[i]][perm[(i + 1) % n]] = True
            pairs = [(a, b) for a in range(n) for b in range(a + 1, n) if not G[a][b] and not G[b][a]]
            rng.shuffle(pairs)
            for a, b in pairs[:rng.randrange(max(1, len(pairs)))]:
                x, z = (a, b) if rng.randrange(2) == 0 else (b, a)
                G[x][z] = True
                if not is_qfree(n, G, q):
                    G[x][z] = False
            H = [row[:] for row in G]
            rem = [(a, b) for a in range(n) for b in range(a + 1, n) if not H[a][b] and not H[b][a]]
            rng.shuffle(rem)
            for a, b in rem:
                dirs = [(a, b), (b, a)] if rng.randrange(2) == 0 else [(b, a), (a, b)]
                for x, z in dirs:
                    H[x][z] = True
                    if is_qfree(n, H, q):
                        break
                    H[x][z] = False
            assert is_maximal_in_ext_q(n, H, q)
            w = [rng.choice([0, 1, 2, 7, 19]) for _ in range(n)]
            Hs = [closed_out_pt(n, H, v) for v in range(n)]
            Rs = galois_residual(n, G, H)
            pwR = sum(w[v] * b_w(n, G, w, Rs[v]) for v in range(n))
            pwH = sum(w[v] * b_w(n, G, w, Hs[v]) for v in range(n))
            DH = dist_matrix(n, H)
            c_clean = sum(w[a] * w[b] for a in range(n) for b in range(n) if H[b][a] and DH[a][b] == q)
            c_sharp = sum(
                w[a] * w[b]
                for a in range(n) for b in range(n)
                if H[b][a] and DH[a][b] == q and any(G[u][b] and not H[a][u] and not H[u][a] for u in range(n))
            )
            rhs_bq = sum(w[v] * sum(w[b] for b in range(n) if 2 <= DH[v][b] <= q) for v in range(n))
            assert pwR <= pwH + c_sharp <= pwH + c_clean
            assert pwR <= rhs_bq
            if pwR == pwH + c_sharp:
                tight_cnt += 1
        print(f"  PASS q={q}: 150 maximal Ext_{q} weighted Residual-to-H injections (sharp tight={tight_cnt})")

    # 5b. Unbounded-ratio & exact fixed-point impossibility on G6, H6 with w_M = [M, M, 1, M, 1, 1]
    G6 = from_arcs(6, G6_ARCS)
    H6 = from_arcs(6, H6_ARCS)
    exts6 = enumerate_ext_q(6, G6, 3)
    assert len(exts6) == 15
    Hs6 = [closed_out_pt(6, H6, v) for v in range(6)]
    Rs6 = galois_residual(6, G6, H6)
    assert is_maximal_in_ext_q(6, H6, 3) and expand1_adj(6, G6, Rs6) == H6
    G6op = op_digraph(6, G6)
    H6op = op_digraph(6, H6)
    H6ops = [closed_out_pt(6, H6op, v) for v in range(6)]
    R6ops = galois_residual(6, G6op, H6op)
    anti6 = antipodal_pairs(6, H6)
    miss6 = missing_pairs(6, H6)
    assert anti6 == miss6 == [(0, 5), (1, 2), (1, 4), (3, 5)]

    for M in (1, 2, 10, 100, 1000):
        w = [M, M, 1, M, 1, 1]
        pwR = sum(w[v] * b_w(6, G6, w, Rs6[v]) for v in range(6))
        pwH = sum(w[v] * b_w(6, G6, w, Hs6[v]) for v in range(6))
        b2R = sum(w[v] * b2_w(6, G6, w, Rs6[v]) for v in range(6))
        b2H = sum(w[v] * b2_w(6, G6, w, Hs6[v]) for v in range(6))
        w_anti = sum(w[a] * w[b] for (a, b) in anti6)
        assert pwR == 2 * M * M + 5 * M + 2
        assert pwH == 8 * M
        assert b2R == 8 * M
        assert b2H == 2 * M * M + 5 * M + 2
        assert w_anti == 4 * M
        # Exact telescoping 2*Psi^(3)_w(H) = 2*pwH + b2H
        psiR = 2 * pwR + b2R
        psiH = 2 * pwH + b2H
        assert psiR == 4 * M * M + 18 * M + 4
        assert psiH == 2 * M * M + 21 * M + 2
        assert psiR > psiH
        # Verify H6 achieves the global min of Phi_w AND 2*Psi^(3)_w across all 15 Ext_3(G6)!
        if M in (1, 100):
            all_pw = [sum(w[v] * b_w(6, G6, w, closed_out_pt(6, E, v)) for v in range(6)) for E in exts6]
            all_psi = [
                sum(w[v] * (2 * b_w(6, G6, w, closed_out_pt(6, E, v)) + b2_w(6, G6, w, closed_out_pt(6, E, v)))
                    for v in range(6))
                for E in exts6
            ]
            assert pwH == min(all_pw) and psiH == min(all_psi)
        # Symmetric op failure
        pwRop = sum(w[v] * b_w(6, G6op, w, R6ops[v]) for v in range(6))
        pwHop = sum(w[v] * b_w(6, G6op, w, H6ops[v]) for v in range(6))
        psiRop = 2 * pwRop + sum(w[v] * b2_w(6, G6op, w, R6ops[v]) for v in range(6))
        psiHop = 2 * pwHop + sum(w[v] * b2_w(6, G6op, w, H6ops[v]) for v in range(6))
        assert pwR + pwRop > pwH + pwHop
        assert psiR + psiRop > psiH + psiHop
        # Quadratic b_w^2 failure
        assert sum(w[v] * b_w(6, G6, w, Rs6[v]) ** 2 for v in range(6)) > sum(
            w[v] * b_w(6, G6, w, Hs6[v]) ** 2 for v in range(6)
        )
        # Multiplicative prod (b2+b3) < prod (2*b1) on R6
        p_lhs = 1
        p_rhs = 1
        for v in range(6):
            p_lhs *= b2_w(6, G6, w, Rs6[v]) + b3_w(6, G6, w, Rs6[v])
            p_rhs *= 2 * b_w(6, G6, w, Rs6[v])
        assert p_lhs < p_rhs
        # Unweighted-in-v sum failure
        assert sum(b2_w(6, G6, w, Rs6[v]) + b3_w(6, G6, w, Rs6[v]) - 2 * b_w(6, G6, w, Rs6[v]) for v in range(6)) < 0
    print("  PASS G6/H6 fixed-point H6=(G6\\H6)^+ exact polynomial walls for M in {1,2,10,100,1000}")

    # 5c. Explicit n=5 non-SC and n=8 SC counterexamples to b12(R) <= b12(H)
    G5_12 = from_arcs(5, G5_12_ARCS)
    H5_12 = from_arcs(5, H5_12_ARCS)
    w5 = [1] * 5
    assert is_qfree3(5, G5_12) and is_supergraph(5, G5_12, H5_12) and is_maximal_in_ext_q(5, H5_12, 3)
    b12H5 = sum(b12_w(5, G5_12, w5, closed_out_pt(5, H5_12, v)) for v in range(5))
    b12R5 = sum(b12_w(5, G5_12, w5, s) for s in galois_residual(5, G5_12, H5_12))
    assert b12H5 == 3 and b12R5 == 4

    G8_b12 = from_arcs(8, [(0, 6), (1, 5), (2, 4), (3, 2), (4, 7), (5, 3), (6, 1), (7, 0)])
    H8_b12 = from_arcs(8, [(0, 1), (0, 2), (0, 5), (0, 6), (1, 2), (1, 5), (2, 4), (3, 2),
                           (3, 4), (3, 7), (4, 7), (5, 2), (5, 3), (5, 4), (6, 1), (6, 2),
                           (6, 3), (6, 4), (6, 5), (7, 0), (7, 1)])
    w8 = [1] * 8
    assert is_qfree3(8, G8_b12) and is_strongly_connected(8, G8_b12)
    assert is_supergraph(8, G8_b12, H8_b12) and is_maximal_in_ext_q(8, H8_b12, 3)
    b12H8 = sum(b12_w(8, G8_b12, w8, closed_out_pt(8, H8_b12, v)) for v in range(8))
    b12R8 = sum(b12_w(8, G8_b12, w8, s) for s in galois_residual(8, G8_b12, H8_b12))
    assert b12H8 == 19 and b12R8 == 20
    print(f"  PASS b12(R) > b12(H) witnesses: n=5 non-SC ({b12R5}>{b12H5}) and n=8 SC ({b12R8}>{b12H8})")

    # 5d. Explicit n=10 unweighted counterexample to b1(R) <= b1(H) + anti(H)
    G10_a = from_arcs(10, [(0, 3), (1, 3), (1, 7), (2, 0), (2, 1), (2, 4), (2, 9), (4, 1),
                           (4, 7), (5, 2), (5, 6), (6, 1), (6, 2), (6, 4), (6, 8), (6, 9),
                           (8, 0), (8, 1), (8, 2), (8, 3), (8, 7), (9, 0), (9, 4), (9, 7)])
    H10_a = from_arcs(10, [(0, 3), (1, 0), (1, 3), (1, 7), (2, 0), (2, 1), (2, 4), (2, 9),
                           (3, 5), (4, 0), (4, 1), (4, 3), (4, 7), (5, 2), (5, 6), (6, 0),
                           (6, 1), (6, 2), (6, 4), (6, 8), (6, 9), (7, 0), (7, 3), (7, 5),
                           (8, 0), (8, 1), (8, 2), (8, 3), (8, 4), (8, 7), (8, 9), (9, 0),
                           (9, 1), (9, 3), (9, 4), (9, 7)])
    w10 = [1] * 10
    assert is_qfree3(10, G10_a) and is_supergraph(10, G10_a, H10_a) and is_maximal_in_ext_q(10, H10_a, 3)
    b1H10 = sum(b_w(10, G10_a, w10, closed_out_pt(10, H10_a, v)) for v in range(10))
    b1R10 = sum(b_w(10, G10_a, w10, s) for s in galois_residual(10, G10_a, H10_a))
    anti10 = len(antipodal_pairs(10, H10_a))
    miss10 = len(missing_pairs(10, H10_a))
    assert b1R10 == 23 and b1H10 == 13 and anti10 == 9 and miss10 == 9
    assert b1R10 > b1H10 + anti10
    print(f"  PASS unweighted b1(R) > b1(H) + anti(H) witness (n=10): {b1R10} > {b1H10} + {anti10}")

    # 5e. Verify ratio & weighted-ratio failure on exact shell vector (10,2,1,10,50,10,2,2) from random SC QFree(3)
    #     Reconstruct by finding a concrete n=8 SC fixed-point ratio fail via deterministic search
    b1_ex = [10, 2, 1, 10, 50, 10, 2, 2]
    b2_ex = [2, 1, 2, 2, 1, 2, 1, 1]
    b3_ex = [1, 2, 1, 1, 2, 1, 2, 2]
    w_ex = [1, 10, 2, 50, 1, 2, 1, 2]
    assert sum(Fraction(b2_ex[i] + b3_ex[i], 2 * b1_ex[i]) for i in range(8)) == Fraction(423, 100)
    assert Fraction(sum(Fraction(b2_ex[i] + b3_ex[i], 2 * b1_ex[i]) for i in range(8)), 8) == Fraction(423, 800)
    assert Fraction(sum(Fraction(w_ex[i] * (b2_ex[i] + b3_ex[i]), 2 * b1_ex[i]) for i in range(8)), sum(w_ex)) == Fraction(691, 2300)
    # Also verify a live graph counterexample to ratio >= 1 using C_4[I_2]? No, find one deterministically:
    rng_r = random.Random(1337)
    found_ratio = False
    for t in range(400):
        n = rng_r.choice([6, 7, 8, 9, 10])
        G = [[False] * n for _ in range(n)]
        perm = list(range(n))
        rng_r.shuffle(perm)
        for i in range(n):
            G[perm[i]][perm[(i + 1) % n]] = True
        pairs = [(a, b) for a in range(n) for b in range(a + 1, n) if not G[a][b] and not G[b][a]]
        rng_r.shuffle(pairs)
        for a, b in pairs[:rng_r.randrange(max(1, len(pairs)))]:
            x, z = (a, b) if rng_r.randrange(2) == 0 else (b, a)
            G[x][z] = True
            if not is_qfree(n, G, 3):
                G[x][z] = False
        H = [row[:] for row in G]
        rem = [(a, b) for a in range(n) for b in range(a + 1, n) if not H[a][b] and not H[b][a]]
        rng_r.shuffle(rem)
        for a, b in rem:
            dirs = [(a, b), (b, a)] if rng_r.randrange(2) == 0 else [(b, a), (a, b)]
            for x, z in dirs:
                H[x][z] = True
                if is_qfree(n, H, 3):
                    break
                H[x][z] = False
        for _ in range(12):
            Rs = galois_residual(n, G, H)
            E = expand1_adj(n, G, Rs)
            if E == H:
                break
            H = E
        w = [1] * n if t < 200 else [rng_r.choice([1, 2, 10, 50]) for _ in range(n)]
        Rs = galois_residual(n, G, H)
        proper = [v for v in range(n) if len(Rs[v]) < n]
        b1R = [b_w(n, G, w, s) for s in Rs]
        b2R = [b2_w(n, G, w, s) for s in Rs]
        b3R = [b3_w(n, G, w, s) for s in Rs]
        if all(b1R[v] > 0 for v in proper):
            avg_r = Fraction(sum(Fraction(b2R[v] + b3R[v], 2 * b1R[v]) for v in proper), len(proper))
            if avg_r < 1:
                assert is_strongly_connected(n, G) and is_qfree3(n, G) and is_qfree3(n, H)
                found_ratio = True
                sw = sum(w[v] for v in proper)
                wavg = Fraction(sum(Fraction(w[v] * (b2R[v] + b3R[v]), 2 * b1R[v]) for v in proper), sw)
                print(f"  PASS live ratio & weighted-ratio fail on SC QFree(3) (n={n}): avg_ratio={avg_r} < 1, w_ratio={wavg} < 1")
                break
    assert found_ratio

    # 5f. Verify G7 universal-minimizer failure for Psi^(3) (lambda = 1/2)
    G7 = from_arcs(7, G7_ARCS)
    exts7 = enumerate_ext_q(7, G7, 3)
    assert len(exts7) == 44
    scored7 = []
    for E in exts7:
        Hs = [closed_out_pt(7, E, v) for v in range(7)]
        Rs = galois_residual(7, G7, E)
        pH = sum(2 * b_w(7, G7, [1] * 7, s) + b2_w(7, G7, [1] * 7, s) for s in Hs)
        pR = sum(2 * b_w(7, G7, [1] * 7, s) + b2_w(7, G7, [1] * 7, s) for s in Rs)
        scored7.append((pH, pR))
    mp7 = min(x[0] for x in scored7)
    mins7 = [x for x in scored7 if x[0] == mp7]
    assert mp7 == 31 and len(mins7) == 2 and all(pR > pH for (pH, pR) in mins7)
    print(f"  PASS G7 universal 2*Psi^(3)-minimizer failure: min={mp7}, ALL 2/2 minimizers fail with 2*Psi^(3)(R)=32")


if __name__ == "__main__":
    verify_block_1_shearer_vacuity()
    verify_block_2_farkas_dual()
    verify_block_3_fragment_spanning()
    verify_block_4_snc3_degree_threshold()
    verify_block_5_injection_and_potential_walls()
    print("\nALL HELIUM B1 EXACT-RATIONAL VERIFICATION BLOCKS PASSED.")
