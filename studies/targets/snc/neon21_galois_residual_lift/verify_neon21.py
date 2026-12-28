#!/usr/bin/env python3
"""Exact zero-float verification suite for Neon #21:
Rosetta Stone Lift & Obstruction Study for SNC, All-q (CH(q)), Weighted SNC, and ES-QK.

Pure Python standard library only. Zero floats, zero complex numbers, zero raw `/` divisions.
All rational arithmetic uses exact `fractions.Fraction`.
"""

from collections import deque
from fractions import Fraction
import itertools
import random


def from_arcs(n, arcs):
    adj = [[False] * n for _ in range(n)]
    for u, v in arcs:
        assert 0 <= u < n and 0 <= v < n and u != v
        adj[u][v] = True
    return adj


def to_arcs(n, adj):
    return [(u, v) for u in range(n) for v in range(n) if adj[u][v]]


def is_oriented(n, adj):
    for u in range(n):
        if adj[u][u]:
            return False
        for v in range(n):
            if adj[u][v] and adj[v][u]:
                return False
    return True


def is_supergraph(n, G, H):
    for u in range(n):
        for v in range(n):
            if G[u][v] and not H[u][v]:
                return False
    return True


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


def reach_le(n, adj, k):
    cur = [[(u == v) for v in range(n)] for u in range(n)]
    for _ in range(k):
        nxt = [row[:] for row in cur]
        for u in range(n):
            for w in range(n):
                if cur[u][w]:
                    for v in range(n):
                        if adj[w][v]:
                            nxt[u][v] = True
        cur = nxt
    return cur


def closed_out(n, adj, X):
    res = set(X)
    for u in X:
        for v in range(n):
            if adj[u][v]:
                res.add(v)
    return frozenset(res)


def closed_out_pt(n, adj, v):
    return frozenset({v} | {w for w in range(n) if adj[v][w]})


def out_boundary(n, adj, X):
    return closed_out(n, adj, X) - X


def b1(n, adj, X):
    return len(out_boundary(n, adj, X))


def b_w(n, adj, w, X):
    return sum((w[y] for y in out_boundary(n, adj, X)), 0)


def b2(n, adj, X):
    Xp = closed_out(n, adj, X)
    return len(closed_out(n, adj, Xp) - Xp)


def b12(n, adj, X):
    Xp = closed_out(n, adj, X)
    return len(closed_out(n, adj, Xp) - X)


def galois_residual_k_sets(n, G, H, k):
    Rle = reach_le(n, G, k)
    Hsets = [closed_out_pt(n, H, u) for u in range(n)]
    Rsets = []
    for v in range(n):
        inter = set(range(n))
        for u in range(n):
            if Rle[u][v]:
                inter &= Hsets[u]
        Rsets.append(frozenset(inter))
    return Rsets


def expand_k_adj(n, G, Rsets, k):
    Rle = reach_le(n, G, k)
    E = [[False] * n for _ in range(n)]
    for v in range(n):
        for x in Rsets[v]:
            for y in range(n):
                if Rle[x][y] and y != v:
                    E[v][y] = True
    return E


def phi_sets(n, G, sets, bfn):
    return sum(bfn(n, G, S) for S in sets)


def phi_w_sets(n, G, w, sets):
    return sum(w[v] * b_w(n, G, w, sets[v]) for v in range(n))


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


def make_cycle(n):
    return from_arcs(n, [(i, (i + 1) % n) for i in range(n)])


def make_circulant(n, jumps):
    arcs = [(i, (i + j) % n) for i in range(n) for j in jumps]
    return from_arcs(n, arcs)


def dist_shells(n, G, v):
    n1 = {u for u in range(n) if G[v][u]}
    n2 = {w for u in n1 for w in range(n) if G[u][w]} - n1 - {v}
    n3 = {z for w in n2 for z in range(n) if G[w][z]} - n2 - n1 - {v}
    return n1, n2, n3


def op_digraph(n, D):
    return [[D[v][u] for v in range(n)] for u in range(n)]


def all_qks(n, D):
    """All absorbing quasi-kernels Q of D (independent sets with B_D(B_D(Q)) = V)."""
    Dop = op_digraph(n, D)
    V = frozenset(range(n))
    qks = []
    for mask in range(1, 1 << n):
        Q = frozenset(v for v in range(n) if (mask >> v) & 1)
        indep = True
        for u in Q:
            for v in Q:
                if D[u][v]:
                    indep = False
                    break
            if not indep:
                break
        if not indep:
            continue
        if closed_out(n, Dop, closed_out(n, Dop, Q)) == V:
            qks.append(Q)
    return qks


def q2_val(n, D):
    return min(len(Q) for Q in all_qks(n, D))


def verify_block_1_allq_galois_residual():
    print("[Block 1] All-q Left-Galois Residual QFree(q) Preservation & k>=2 Supergraph Separation")
    families = [
        ("C_4", 4, make_cycle(4), 1),
        ("C_5", 5, make_cycle(5), 11),
        ("C_6", 6, make_cycle(6), 243),
        ("C_7(1,2)", 7, make_circulant(7, [1, 2]), 1),
    ]
    total_checked = 0
    for name, n, G, expected_exts in families:
        assert is_qfree(n, G, 3)
        exts = enumerate_ext_q(n, G, 3)
        assert len(exts) == expected_exts, (name, len(exts), expected_exts)
        for H in exts:
            for k in (1, 2):
                Rs = galois_residual_k_sets(n, G, H, k)
                Ek = expand_k_adj(n, G, Rs, k)
                assert is_qfree(n, Ek, 3)
                if k == 1:
                    assert is_supergraph(n, G, Ek)
                total_checked += 1
        print(f"  PASS {name}: |Ext_3|={len(exts)}, k in {{1,2}} QFree(3) verified")

    # k = 2 supergraph separation on G = H = C_4
    C4 = make_cycle(4)
    R2_C4 = galois_residual_k_sets(4, C4, C4, 2)
    assert all(len(s) == 0 for s in R2_C4), "Expected R^(2)_v = empty on C_4 with H = C_4"
    E2_C4 = expand_k_adj(4, C4, R2_C4, 2)
    assert not is_supergraph(4, C4, E2_C4)
    # Artificially forcing v in R^(2)_v gives G^{<=2}, which creates 2-cycle 0 -> 2 -> 0
    R2_forced = [frozenset({v}) for v in range(4)]
    E2_forced = expand_k_adj(4, C4, R2_forced, 2)
    assert E2_forced[0][2] and E2_forced[2][0] and not is_qfree(4, E2_forced, 3)
    print("  PASS k=2 separation on C_4: R^(2)_v = empty; forced reflexive lift creates digon 0 <-> 2")

    # Strongly connected oriented Petersen graph (girth 5, QFree(4))
    pet_arcs = [
        (0, 1), (1, 2), (2, 3), (3, 4), (4, 0),
        (5, 7), (7, 9), (9, 6), (6, 8), (8, 5),
        (0, 5), (6, 1), (2, 7), (8, 3), (4, 9),
    ]
    Pet = from_arcs(10, pet_arcs)
    assert shortest_cycle_len(10, Pet) == 5
    assert is_strongly_connected(10, Pet)
    assert is_qfree(10, Pet, 4)
    rng = random.Random(2101)
    for _ in range(25):
        H = [row[:] for row in Pet]
        pairs = [(u, v) for u in range(10) for v in range(u + 1, 10) if not H[u][v] and not H[v][u]]
        rng.shuffle(pairs)
        for u, v in pairs:
            dirs = [(u, v), (v, u)] if rng.randrange(2) == 0 else [(v, u), (u, v)]
            for a, b in dirs:
                H[a][b] = True
                if is_qfree(10, H, 4):
                    break
                H[a][b] = False
        assert is_maximal_in_ext_q(10, H, 4)
        for k in (1, 2, 3):
            Rs = galois_residual_k_sets(10, Pet, H, k)
            Ek = expand_k_adj(10, Pet, Rs, k)
            assert is_qfree(10, Ek, 4)
            if k == 1:
                assert is_supergraph(10, Pet, Ek)
    print("  PASS oriented Petersen (n=10, girth=5, QFree(4)): 25 maximal Ext_4 x k in {1,2,3} verified")


def verify_block_2_ext3_obstructions():
    print("[Block 2] Sharp 4-5-6 Ext_3(G) Bifurcation & Minimal Obstruction Witnesses")

    # 2a0. Exhaustive check over ALL labeled QFree(3) pairs (G, H) for orders n = 1..4
    # Confirming 0 failures at n <= 3, and at n = 4: 24 disconnected maximal failures,
    # 0 weakly connected maximal failures, and 0 global Phi_1-minimizer failures!
    def is_weakly_connected(n, adj):
        if n <= 1:
            return True
        seen = {0}
        stack = [0]
        while stack:
            u = stack.pop()
            for v in range(n):
                if v not in seen and (adj[u][v] or adj[v][u]):
                    seen.add(v)
                    stack.append(v)
        return len(seen) == n

    max_fails_by_n = {}
    weak_max_fails_by_n = {}
    min_fails_by_n = {}
    for n in (1, 2, 3, 4):
        pairs = [(u, v) for u in range(n) for v in range(u + 1, n)]
        m_fail = w_fail = g_fail = 0
        for choices in itertools.product((0, 1, 2), repeat=len(pairs)):
            G = [[False] * n for _ in range(n)]
            for (u, v), c in zip(pairs, choices):
                if c == 1:
                    G[u][v] = True
                elif c == 2:
                    G[v][u] = True
            if not is_qfree(n, G, 3):
                continue
            exts = enumerate_ext_q(n, G, 3)
            p1s = [phi_sets(n, G, [closed_out_pt(n, H, v) for v in range(n)], b1) for H in exts]
            mp = min(p1s)
            wk = is_weakly_connected(n, G)
            for i, H in enumerate(exts):
                is_max = is_maximal_in_ext_q(n, H, 3)
                is_min = (p1s[i] == mp)
                if is_max or is_min:
                    pR = phi_sets(n, G, galois_residual_k_sets(n, G, H, 1), b1)
                    if pR > p1s[i]:
                        if is_max:
                            m_fail += 1
                            if wk:
                                w_fail += 1
                        if is_min:
                            g_fail += 1
        max_fails_by_n[n] = m_fail
        weak_max_fails_by_n[n] = w_fail
        min_fails_by_n[n] = g_fail
    assert max_fails_by_n == {1: 0, 2: 0, 3: 0, 4: 24}
    assert weak_max_fails_by_n == {1: 0, 2: 0, 3: 0, 4: 0}
    assert min_fails_by_n == {1: 0, 2: 0, 3: 0, 4: 0}
    G4 = from_arcs(4, [(0, 1), (1, 2)])
    H4 = from_arcs(4, [(0, 1), (1, 2), (2, 3), (3, 0)])
    assert is_qfree(4, G4, 3) and is_supergraph(4, G4, H4) and is_maximal_in_ext_q(4, H4, 3)
    assert phi_sets(4, G4, [closed_out_pt(4, H4, v) for v in range(4)], b1) == 2
    assert phi_sets(4, G4, galois_residual_k_sets(4, G4, H4, 1), b1) == 3
    print("  PASS exhaustive n<=4 QFree(3): max fails={1:0,2:0,3:0,4:24}, weak=0, global-min=0; witness (G_4,H_4) Phi_1 2<3")

    # 2a. Exhaustive check on all strongly connected QFree(3) digraphs on n <= 5
    # n = 4: only C_4 (already verified, |Ext_3| = 1)
    # n = 5: girth-5 => C_5; girth-4 => contains C_4 = 0->1->2->3->0, chords (0,2),(1,3) blocked
    sc_n5_graphs = 0
    sc_n5_exts = 0
    pairs4 = [(0, 4), (1, 4), (2, 4), (3, 4)]
    for choices in itertools.product((0, 1, 2), repeat=4):
        G = from_arcs(5, [(0, 1), (1, 2), (2, 3), (3, 0)])
        for (u, v), c in zip(pairs4, choices):
            if c == 1:
                G[u][v] = True
            elif c == 2:
                G[v][u] = True
        if not is_qfree(5, G, 3) or not is_strongly_connected(5, G):
            continue
        sc_n5_graphs += 1
        exts = enumerate_ext_q(5, G, 3)
        p1s = [phi_sets(5, G, [closed_out_pt(5, H, v) for v in range(5)], b1) for H in exts]
        mp = min(p1s)
        for i, H in enumerate(exts):
            sc_n5_exts += 1
            if p1s[i] == mp or is_maximal_in_ext_q(5, H, 3):
                Rs = galois_residual_k_sets(5, G, H, 1)
                assert phi_sets(5, G, Rs, b1) <= p1s[i]
    assert sc_n5_graphs == 16
    print(f"  PASS exhaustive n<=5 strongly connected QFree(3): {sc_n5_graphs} C_4-supergraphs ({sc_n5_exts} Ext_3), 0 failures")

    # 2b. Minimal non-SC maximal Ext_3 counterexample (n = 5)
    G5 = from_arcs(5, [(0, 3), (0, 4), (1, 0), (1, 4), (2, 4), (3, 4)])
    H5 = from_arcs(5, [(0, 3), (0, 4), (1, 0), (1, 4), (2, 1), (2, 4), (3, 2), (3, 4)])
    assert is_qfree(5, G5, 3) and is_supergraph(5, G5, H5) and is_maximal_in_ext_q(5, H5, 3)
    pH5 = phi_sets(5, G5, [closed_out_pt(5, H5, v) for v in range(5)], b1)
    pR5 = phi_sets(5, G5, galois_residual_k_sets(5, G5, H5, 1), b1)
    assert pH5 == 2 and pR5 == 3
    print(f"  PASS minimal non-SC maximal Ext_3 witness (n=5): Phi_1(H_5)={pH5} < {pR5}=Phi_1(G_5 \\ H_5)")

    # 2c. Minimal strongly connected maximal + global Phi_1-minimizer obstruction (n = 6)
    G6 = from_arcs(6, [(0, 1), (1, 5), (2, 0), (2, 3), (3, 1), (4, 2), (5, 2), (5, 4)])
    H6 = from_arcs(6, [(0, 1), (0, 3), (1, 5), (2, 0), (2, 3), (3, 1),
                       (4, 0), (4, 2), (4, 3), (5, 2), (5, 4)])
    assert is_strongly_connected(6, G6) and is_qfree(6, G6, 3)
    exts6 = enumerate_ext_q(6, G6, 3)
    assert len(exts6) == 15
    p1_exts6 = [phi_sets(6, G6, [closed_out_pt(6, E, v) for v in range(6)], b1) for E in exts6]
    assert min(p1_exts6) == 8
    assert is_supergraph(6, G6, H6) and is_maximal_in_ext_q(6, H6, 3)
    H6_sets = [closed_out_pt(6, H6, v) for v in range(6)]
    R6_sets = galois_residual_k_sets(6, G6, H6, 1)
    pH6 = phi_sets(6, G6, H6_sets, b1)
    pR6 = phi_sets(6, G6, R6_sets, b1)
    assert pH6 == 8 and pR6 == 9
    # Verify total boundary disjointness B_R cap (B_H cup B_H^op) = empty
    BR6 = {(v, y) for v in range(6) for y in out_boundary(6, G6, R6_sets[v])}
    BH6 = {(v, y) for v in range(6) for y in out_boundary(6, G6, H6_sets[v])}
    BH6_sym = BH6 | {(y, v) for (v, y) in BH6}
    assert len(BR6) == 9 and len(BH6) == 8 and len(BR6 & BH6_sym) == 0
    # Verify every missing pair in H6 is doubly blocked as antipodal vertices of a C_4 in H6
    missing6 = [(u, v) for u in range(6) for v in range(u + 1, 6) if not H6[u][v] and not H6[v][u]]
    assert missing6 == [(0, 5), (1, 2), (1, 4), (3, 5)]
    for u, v in missing6:
        has_2path_uv = any(H6[u][w] and H6[w][v] for w in range(6))
        has_2path_vu = any(H6[v][w] and H6[w][u] for w in range(6))
        assert has_2path_uv and has_2path_vu, f"Missing pair {(u, v)} not C_4-antipodal!"
    print(
        f"  PASS minimal SC maximal+global-min Ext_3 witness (n=6): |Ext_3|=15, "
        f"Phi_1(H_6)={pH6} < {pR6}=Phi_1(R_6), B_R cap (B_H u B_H^op)=empty, "
        f"all 4 missing pairs C_4-antipodal"
    )

    # 2d. Strongest obstruction (n = 7): EVERY ONE of the 17 global Phi_1-minimizers fails!
    G7 = from_arcs(7, [(0, 4), (1, 0), (1, 2), (1, 5), (2, 0), (2, 6),
                       (3, 1), (3, 2), (3, 5), (4, 3), (5, 6), (6, 4)])
    assert is_strongly_connected(7, G7) and is_qfree(7, G7, 3)
    exts7 = enumerate_ext_q(7, G7, 3)
    assert len(exts7) == 44
    p1_exts7 = [phi_sets(7, G7, [closed_out_pt(7, E, v) for v in range(7)], b1) for E in exts7]
    mp7 = min(p1_exts7)
    assert mp7 == 10
    min_idxs7 = [i for i, p in enumerate(p1_exts7) if p == mp7]
    assert len(min_idxs7) == 17
    res_vals7 = []
    for i in min_idxs7:
        Rs = galois_residual_k_sets(7, G7, exts7[i], 1)
        pR = phi_sets(7, G7, Rs, b1)
        assert pR > mp7
        res_vals7.append(pR)
    assert set(res_vals7) == {11, 12}
    print(
        f"  PASS universal-minimizer Ext_3 witness (n=7): |Ext_3|=44, min Phi_1={mp7}, "
        f"ALL 17/17 global minimizers fail with Phi_1(R) in {sorted(set(res_vals7))}"
    )


def verify_block_3_higher_shells():
    print("[Block 3] Higher-Shell Potentials: b_2 Non-Submodularity vs. b_12 Submodularity & Ext_3 Failure")

    # b_2 non-submodularity on C_4: X = {0, 1}, Y = {1, 2}? Check explicitly!
    # In C_4 (0->1->2->3->0):
    # X = {0, 1}: X+ = {0,1,2}, X++ = {0,1,2,3} => b2(X) = 1
    # Wait: take G = path 0->1->2->3 (QFree(3)):
    # X = {0, 1}: X+ = {0,1,2}, X++ = {0,1,2,3} => b2(X) = 1
    # Take G on 4 vertices with 0->1, 1->2, 2->3, 0->2 (transitive, QFree(3)):
    # Better: explicit n = 4 QFree(3) witness for b_2 non-submodularity:
    # 0 -> 1 -> 2, 3 -> 1, 3 -> 2? Try X = {0, 2}, Y = {0, 1}:
    # In 0 -> 1 -> 2 (n = 3, acyclic hence QFree(3)):
    # X = {0, 1}: X+ = {0, 1, 2}, X++ = {0, 1, 2} => b2(X) = 0
    # Y = {0, 2}: Y+ = {0, 1, 2}, Y++ = {0, 1, 2} => b2(Y) = 0
    # X cap Y = {0}: {0}+ = {0, 1}, {0}++ = {0, 1, 2} => b2({0}) = 1!
    # X cup Y = {0, 1, 2}: b2 = 0.
    # So b2(X cap Y) + b2(X cup Y) = 1 + 0 = 1 > 0 + 0 = b2(X) + b2(Y)!!
    P3 = from_arcs(3, [(0, 1), (1, 2)])
    assert is_qfree(3, P3, 3)
    X, Y = frozenset({0, 1}), frozenset({0, 2})
    lhs_b2 = b2(3, P3, X & Y) + b2(3, P3, X | Y)
    rhs_b2 = b2(3, P3, X) + b2(3, P3, Y)
    assert lhs_b2 == 1 and rhs_b2 == 0 and lhs_b2 > rhs_b2
    print(f"  PASS minimal b_2 non-submodularity witness (P_3, n=3): b_2({{0}})+b_2(V)={lhs_b2} > {rhs_b2}=b_2({{0,1}})+b_2({{0,2}})")

    # b_12 submodularity check across all pairs of subsets on G6
    G6 = from_arcs(6, [(0, 1), (1, 5), (2, 0), (2, 3), (3, 1), (4, 2), (5, 2), (5, 4)])
    subsets6 = [frozenset(v for v in range(6) if (m >> v) & 1) for m in range(1 << 6)]
    for A in subsets6:
        for B in subsets6:
            assert b12(6, G6, A & B) + b12(6, G6, A | B) <= b12(6, G6, A) + b12(6, G6, B)
    print("  PASS exhaustive b_12 submodularity check on G_6 (4096 subset pairs)")

    # Yet Phi_12(G \ H) <= Phi_12(H) STILL fails on maximal Ext_3 at n = 5
    G5_12 = from_arcs(5, [(0, 3), (1, 0)])
    H5_12 = from_arcs(5, [(0, 3), (1, 0), (1, 4), (2, 1), (3, 2), (4, 0), (4, 3)])
    assert is_qfree(5, G5_12, 3) and is_supergraph(5, G5_12, H5_12) and is_maximal_in_ext_q(5, H5_12, 3)
    pH12 = phi_sets(5, G5_12, [closed_out_pt(5, H5_12, v) for v in range(5)], b12)
    pR12 = phi_sets(5, G5_12, galois_residual_k_sets(5, G5_12, H5_12, 1), b12)
    assert pH12 == 3 and pR12 == 4
    print(f"  PASS maximal Ext_3 witness failing Phi_12(R)<=Phi_12(H) (n=5): Phi_12(H)={pH12} < {pR12}=Phi_12(R)")


def verify_block_4_snc3_and_ch3():
    print("[Block 4] All-q SNC(q) Tightness at q=3 & Random Sink-Free QFree(3) Audit")
    # Tight families where min_v (|N^2| + |N^3| - 2|N^1|) == 0
    tight_cases = [
        ("C_4", 4, make_cycle(4)),
        ("C_5", 5, make_cycle(5)),
        ("C_7(1,2)", 7, make_circulant(7, [1, 2])),
        ("C_10(1,2,3)", 10, make_circulant(10, [1, 2, 3])),
    ]
    # Also C_4[TT_2] (8 vertices, blowup of C_4 by transitive 2-tournaments)
    c4_tt2_arcs = []
    for i in range(4):
        c4_tt2_arcs.append((2 * i, 2 * i + 1))
        for a in (0, 1):
            for b in (0, 1):
                c4_tt2_arcs.append((2 * i + a, 2 * ((i + 1) % 4) + b))
    tight_cases.append(("C_4[TT_2]", 8, from_arcs(8, c4_tt2_arcs)))

    for name, n, G in tight_cases:
        assert is_qfree(n, G, 3)
        best_margin = None
        for v in range(n):
            n1, n2, n3 = dist_shells(n, G, v)
            assert len(n1) + len(n2) + len(n3) + 1 <= n
            margin = len(n2) + len(n3) - 2 * len(n1)
            if best_margin is None or margin > best_margin:
                best_margin = margin
        assert best_margin == 0, (name, best_margin)
        print(f"  PASS tight SNC(3) family {name} (n={n}): max_v (|N^2|+|N^3|-2|N^1|) = 0")

    rng = random.Random(2104)
    tested = 0
    for _ in range(500):
        n = rng.choice([5, 6, 7, 8, 9])
        G = [[False] * n for _ in range(n)]
        pairs = [(u, v) for u in range(n) for v in range(u + 1, n)]
        rng.shuffle(pairs)
        for u, v in pairs:
            if rng.randrange(3) < 2:
                a, b = (u, v) if rng.randrange(2) == 0 else (v, u)
                G[a][b] = True
                if not is_qfree(n, G, 3):
                    G[a][b] = False
        if not all(any(G[v]) for v in range(n)):
            continue
        tested += 1
        assert any(
            len(n2) + len(n3) >= 2 * len(n1)
            for v in range(n)
            for n1, n2, n3 in [dist_shells(n, G, v)]
        )
    print(f"  PASS SNC(3) audit: {tested} sink-free QFree(3) digraphs on n in [5..9], 0 violations")


def verify_block_5_weighted_residual_and_weighted_snc():
    print("[Block 5] Weighted Saturation-Contraction Phi_w(R) <= Phi_w(H) & Exact-Rational Weighted SNC")
    rng = random.Random(2105)
    sat_checked = 0
    for _ in range(25):
        n = 5
        G = [[False] * n for _ in range(n)]
        for u in range(n):
            for v in range(u + 1, n):
                r = rng.randrange(3)
                if r == 1:
                    G[u][v] = True
                elif r == 2:
                    G[v][u] = True
        w = [rng.randrange(0, 4) for _ in range(n)]  # includes zero weights!
        exts = enumerate_ext_q(n, G, 2)
        for H in exts[:120]:
            Hsets = [closed_out_pt(n, H, v) for v in range(n)]
            is_sat = True
            for v in range(n):
                non_in = [y for y in range(n) if y not in Hsets[v] and not H[y][v]]
                base_b = b_w(n, G, w, Hsets[v])
                for r in range(1, len(non_in) + 1):
                    for comb in itertools.combinations(non_in, r):
                        if b_w(n, G, w, Hsets[v] | frozenset(comb)) < base_b:
                            is_sat = False
                            break
                    if not is_sat:
                        break
                if not is_sat:
                    break
            if is_sat:
                Rs = galois_residual_k_sets(n, G, H, 1)
                assert phi_w_sets(n, G, w, Rs) <= phi_w_sets(n, G, w, Hsets)
                sat_checked += 1
    print(f"  PASS weighted b_w-saturated Phi_w(R) <= Phi_w(H): {sat_checked} instances (with 0-weights), 0 failures")

    # Exact rational weighted SNC verification on 200 deterministic oriented graphs
    wsnc_checked = 0
    for _ in range(200):
        n = rng.choice([4, 5, 6, 7, 8])
        G = [[False] * n for _ in range(n)]
        for u in range(n):
            for v in range(u + 1, n):
                r = rng.randrange(3)
                if r == 1:
                    G[u][v] = True
                elif r == 2:
                    G[v][u] = True
        w = [Fraction(rng.randrange(0, 20), rng.randrange(1, 7)) for _ in range(n)]
        ok = False
        for v in range(n):
            n1, n2, _ = dist_shells(n, G, v)
            w1 = sum((w[u] for u in n1), Fraction(0))
            w2 = sum((w[u] for u in n2), Fraction(0))
            if w2 >= w1:
                ok = True
                break
        assert ok
        wsnc_checked += 1
    print(f"  PASS exact-Fraction Weighted SNC: {wsnc_checked} oriented graphs (nonnegative rationals), 0 failures")


def verify_block_6_es_qk_duality_and_decoupling():
    print("[Block 6] ES-QK Sign-Inversion Equivalence & Decoupling Witnesses")

    # 6a. Verify exact algebraic sign-inversion equivalence on all QKs of G_es with rational weights
    G_es = from_arcs(7, [(0, 1), (1, 2), (2, 3), (3, 4), (3, 6),
                         (4, 5), (5, 0), (5, 1), (5, 3), (5, 6), (6, 0)])
    assert is_oriented(7, G_es) and is_strongly_connected(7, G_es)
    G_es_op = op_digraph(7, G_es)
    qks_in = all_qks(7, G_es)
    qks_out = all_qks(7, G_es_op)
    half = Fraction(1, 2)
    weights_list = [
        [Fraction(1)] * 7,
        [Fraction(1, 3), Fraction(5, 2), Fraction(0), Fraction(7, 4), Fraction(2), Fraction(1, 5), Fraction(3)],
    ]
    equiv_checks = 0
    for D, qks in [(G_es, qks_in), (G_es_op, qks_out)]:
        Dop = op_digraph(7, D)
        for f in weights_list:
            tot = sum(f, Fraction(0))
            for Q in qks:
                inN_Q = out_boundary(7, Dop, Q)
                half_wt = sum((f[u] for u in inN_Q), Fraction(0)) + half * sum((f[u] for u in Q), Fraction(0))
                b1_val = sum((f[u] for u in out_boundary(7, Dop, Q)), Fraction(0))
                b2_val = sum((f[u] for u in out_boundary(7, Dop, closed_out(7, Dop, Q))), Fraction(0))
                assert (half_wt >= half * tot) == (b2_val <= b1_val)
                equiv_checks += 1
    print(f"  PASS exact Fraction sign-inversion equivalence h_f(Q)>=(1/2)f(V) <=> b(Q^+)<=b(Q) ({equiv_checks} checks)")

    # 6b. Anti-Seymour unique minimum out-quasi-kernel witness on G_es (n = 7)
    seymour_verts = set()
    for v in range(7):
        n1, n2, _ = dist_shells(7, G_es, v)
        if len(n2) >= len(n1):
            seymour_verts.add(v)
    assert seymour_verts == {0, 1, 2, 3, 4, 6}
    n1_5, n2_5, _ = dist_shells(7, G_es, 5)
    assert len(n1_5) == 4 and len(n2_5) == 2  # strictly anti-Seymour!
    min_out_size = min(len(Q) for Q in qks_out)
    min_out_qks = [sorted(Q) for Q in qks_out if len(Q) == min_out_size]
    assert min_out_size == 1 and min_out_qks == [[5]]
    # Half-credit of {5} in G_es_op is 4 + 1/2 = 9/2 > 7/2
    h_5 = Fraction(len(n1_5)) + half * Fraction(1)
    assert h_5 == Fraction(9, 2) and h_5 > Fraction(7, 2)
    print(
        f"  PASS anti-Seymour unique min out-QK witness (n=7): Seymour={sorted(seymour_verts)}, "
        f"unique min out-QK=[5] with |N^+(5)|=4 > 2=|N^++(5)|, h_1({{5}})={h_5} > 7/2"
    )

    # 6c. Non-monotonicity of q_2 under H |-> (G \ H)^+
    C7 = make_cycle(7)
    H_inc = from_arcs(7, to_arcs(7, C7) + [(0, 5)])
    assert is_oriented(7, H_inc) and is_supergraph(7, C7, H_inc)
    qks_H_inc = all_qks(7, H_inc)
    assert frozenset({2, 5}) in qks_H_inc and frozenset({0, 3}) not in qks_H_inc
    Rp_inc = expand_k_adj(7, C7, galois_residual_k_sets(7, C7, H_inc, 1), 1)
    qH_inc, qRp_inc = q2_val(7, H_inc), q2_val(7, Rp_inc)
    assert qH_inc == 2 and qRp_inc == 3

    G_dec = from_arcs(7, [(0, 1), (1, 2), (1, 3), (2, 3), (3, 4),
                          (4, 5), (5, 6), (6, 0), (6, 1), (6, 4)])
    assert is_oriented(7, G_dec) and is_strongly_connected(7, G_dec)
    Rp_dec = expand_k_adj(7, G_dec, galois_residual_k_sets(7, G_dec, G_dec, 1), 1)
    qH_dec, qRp_dec = q2_val(7, G_dec), q2_val(7, Rp_dec)
    assert qH_dec == 2 and qRp_dec == 1
    print(
        f"  PASS non-monotonicity of q_2 under H |-> (G \\ H)^+: "
        f"increase ({qH_inc} -> {qRp_inc}) and decrease ({qH_dec} -> {qRp_dec})"
    )


def main():
    verify_block_1_allq_galois_residual()
    verify_block_2_ext3_obstructions()
    verify_block_3_higher_shells()
    verify_block_4_snc3_and_ch3()
    verify_block_5_weighted_residual_and_weighted_snc()
    verify_block_6_es_qk_duality_and_decoupling()
    print("ALL VERIFICATION BLOCKS PASSED (exact integer/Fraction arithmetic, 0 floats)")


if __name__ == "__main__":
    main()
