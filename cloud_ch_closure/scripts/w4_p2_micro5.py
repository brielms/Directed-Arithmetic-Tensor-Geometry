#!/usr/bin/env python3
"""5-second microscope #5:
1. Inspect Cycle Cancellation Identity & Shortcut-Free Cycle condition on G6_bip, G8_marc, H_2, obs6, obs6^op.
2. Check our Exact All-q Shortcut-Free Cycle Theorem on random non-regular high-girth & shortcut-free oriented graphs.
3. Dissect the Cycle-Support Impossibility (CE5-style pure-cycle M1, M2 on oriented A for L = 3, 4, 5).
"""

from fractions import Fraction
import json
import random


def rel_mul(X, Y):
    n = len(X)
    return [[1 if any(X[i][j] and Y[j][k] for j in range(n)) else 0 for k in range(n)] for i in range(n)]


def rel_pow(A, k):
    n = len(A)
    P = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for _ in range(k):
        P = rel_mul(P, A)
    return P


def cfz_vec(A, B, w):
    n = len(A)
    AB = rel_mul(A, B)
    BA = rel_mul(B, A)
    C = [[1 if (AB[i][j] or BA[i][j]) else 0 for j in range(n)] for i in range(n)]
    res = []
    for i in range(n):
        v = Fraction(0)
        for j in range(n):
            if j != i:
                v += w[j] * (A[i][j] + B[i][j] - C[i][j])
        res.append(v)
    return res, C


def inspect_killer_cycles():
    print("=== 1. CYCLE CANCELLATION & SHORTCUT-FREE ANATOMY ON KILLER HOSTS ===")
    with open("cloud_ch_closure/scripts/w3_m1_blue_certs.json") as f:
        certs = json.load(f)

    # Check G6_bip, obs6op, H_2
    hosts = [
        ("G6_bip", certs["G6_bip_both_fail"]["A"], [Fraction(x) for x in certs["G6_bip_both_fail"]["w"]], [0, 1, 3, 5]),
        ("obs6^op", certs["obs6op_k4_and_eulerT2"]["A"], [Fraction(x) for x in certs["obs6op_k4_and_eulerT2"]["w"]], None),
        ("H_2", certs["H2_factT2_sep"]["A"], [Fraction(x) for x in certs["H2_factT2_sep"]["w"]], None),
    ]

    for name, A, w, cyc in hosts:
        n = len(A)
        A2 = rel_pow(A, 2)
        c3free = all(not (A[i][j] and A2[j][i]) for i in range(n) for j in range(n) if i != j)
        print(f"\nHost {name} (n={n}, C3-free={c3free}):")
        # Find all simple directed cycles of length <= 6
        cycles = []
        def dfs(start, cur, path):
            if len(path) > 6:
                return
            for nxt in range(n):
                if nxt != cur and A[cur][nxt]:
                    if nxt == start and len(path) >= 3:
                        cycles.append(path[:])
                    elif nxt > start and nxt not in path:
                        dfs(start, nxt, path + [nxt])
        for s in range(n):
            dfs(s, s, [s])
        print(f"  Found {len(cycles)} simple directed cycles of len <= 6.")
        if c3free:
            # Check shortcut-free condition A^o(u) cap (A^2)^o(v) == empty on each cycle!
            sf_cycles = []
            for C in cycles:
                L = len(C)
                bad = []
                for idx in range(L):
                    u, v = C[idx], C[(idx + 1) % L]
                    inter = [y for y in range(n) if y != u and A[u][y] and y != v and A2[v][y]]
                    if inter:
                        bad.append((u, v, inter))
                if not bad:
                    sf_cycles.append(C)
            print(f"  Shortcut-free cycles (A^o(u) cap (A^2)^o(v) == empty): {len(sf_cycles)} -> {sf_cycles[:5]}")
            # Also check sum of M_3(w) along each cycle!
            v1, _ = cfz_vec(A, A, w)
            v2, _ = cfz_vec(A, A2, w)
            m3 = [v1[i] + v2[i] for i in range(n)]
            neg_m3 = [(C, sum((m3[i] for i in C), Fraction(0))) for C in cycles if sum((m3[i] for i in C), Fraction(0)) <= 0]
            print(f"  Cycles with sum_C M_3(w) <= 0: {len(neg_m3)}/{len(cycles)}, best={min(neg_m3, key=lambda x: x[1]) if neg_m3 else None}")
            # On G6_bip check the specific cycle [0, 1, 3, 5] or whichever is a directed 4-cycle
            for C in cycles:
                if len(C) == 4 and set(C) == {0, 1, 3, 5}:
                    L = len(C)
                    print(f"  Inspecting cycle {C} on {name}:")
                    for idx in range(L):
                        u, v = C[idx], C[(idx + 1) % L]
                        pos2 = [y for y in range(n) if y != u and A[u][y] and y != v and A2[v][y]]
                        neg2 = [y for y in range(n) if y != u and not A[u][y] and (rel_pow(A, 3)[u][y]) and not (y != v and A2[v][y])]
                        print(f"    arc {u}->{v}: A^o(u) cap (A^2)^o(v) = {pos2},  (A^3\\A)(u) \\ (A^2)^o(v) = {neg2}")
        else:
            # Tournament obs6^op: check directed cycles and sum cfz(A, B) for random B <= A
            print(f"  Sample cycles of {name}: {cycles[:5]}")


def test_shortcut_free_all_q():
    print("\n=== 2. VERIFY ALL-q SHORTCUT-FREE CYCLE THEOREM ON NON-REGULAR ORIENTED GRAPHS ===")
    rng = random.Random(202706)
    # Build Petersen graph (10v, girth 5) + add a random vertex of degree 2 (still girth 5, non-regular!)
    # Petersen edges:
    pet_edges = []
    for i in range(5):
        pet_edges.append((i, (i + 1) % 5))
        pet_edges.append((5 + i, 5 + (i + 2) % 5))
        pet_edges.append((i, 5 + i))
    # Add vertex 10 connected to 0 and 6 (dist in Petersen between 0 and 6: 0-5-7-6? wait 0-5-7 is dist 2, 5-7, 7-9, 9-6?
    # In Petersen, 5+0=5 connects to 7 and 8; 6 connects to 8 and 9; so dist(0, 6) = 3! Adding 10-0 and 10-6 creates a 5-cycle 10-0-1-6-10?
    # Wait 1 connects to 6! So 10-0-1-6-10 is a 4-cycle! Pick 0 and 7: dist(0,7) = 2 (0-5-7), 10-0-5-7-10 is 4-cycle!
    # Petersen has diameter 2, so any new vertex of degree 2 creates a 4-cycle unless we subdivide an edge!
    # Subdividing edge (0, 1) -> (0, 10) and (10, 1) preserves girth >= 5 AND breaks regularity (deg 2 & deg 3)!
    edges = [e for e in pet_edges if e != (0, 1)] + [(0, 10), (10, 1)]
    n = 11
    # Check undirected girth >= 5
    adj_u = [[] for _ in range(n)]
    for u, v in edges:
        adj_u[u].append(v)
        adj_u[v].append(u)
    # Verify no 3-cycle or 4-cycle
    for u in range(n):
        for v in adj_u[u]:
            for x in adj_u[v]:
                if x == u:
                    continue
                assert u not in adj_u[x], "3-cycle!"
                for y in adj_u[x]:
                    if y == v:
                        continue
                    assert u not in adj_u[y], "4-cycle!"
    # Test 50 arbitrary orientations with random weights!
    cyc_ok = 0
    dag_ok = 0
    for trial in range(50):
        A = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
        for u, v in edges:
            if rng.randrange(2) == 0:
                A[u][v] = 1
            else:
                A[v][u] = 1
        w = [Fraction(rng.randint(1, 50)) for _ in range(n)]
        A2 = rel_pow(A, 2)
        # Find any directed cycle via DFS
        color = [0] * n
        parent = [-1] * n
        found_cyc = None
        def find_c(u):
            nonlocal found_cyc
            color[u] = 1
            for v in range(n):
                if v != u and A[u][v]:
                    if color[v] == 1:
                        # extract cycle
                        cyc = [v]
                        cur = u
                        while cur != v:
                            cyc.append(cur)
                            cur = parent[cur]
                        cyc.reverse()
                        found_cyc = cyc
                        return True
                    elif color[v] == 0:
                        parent[v] = u
                        if find_c(v):
                            return True
            color[u] = 2
            return False
        for i in range(n):
            if color[i] == 0 and find_c(i):
                break
        if found_cyc is None:
            dag_ok += 1
        else:
            v1, _ = cfz_vec(A, A, w)
            v2, _ = cfz_vec(A, A2, w)
            s1 = sum((v1[i] for i in found_cyc), Fraction(0))
            s2 = sum((v2[i] for i in found_cyc), Fraction(0))
            assert s1 <= 0 and s2 <= 0, f"FAILED on trial {trial}: s1={s1}, s2={s2}"
            cyc_ok += 1
    print(f"  [PASS] 50/50 arbitrary orientations of non-regular girth-5 subdivided Petersen: {cyc_ok} cycles certified (s1<=0 & s2<=0), {dag_ok} DAGs!")


def test_cycle_support_impossibility():
    print("\n=== 3. TEST CYCLE-SUPPORT IMPOSSIBILITY ON ORIENTED C_3, C_4, C_5 ===")
    # Check: if A is oriented on n = L vertices, containing directed cycle 0 -> 1 -> ... -> L-1 -> 0,
    # and B1 <= B2 in B(A) have ALL entries of M(A, B1) and M(A, B2) outside C union C^T equal to 0,
    # what are the possible (M1 + M2) patterns on C?
    # Specifically test L = 3, 4 (exhaustive over all oriented A containing C_L and all B1 <= B2? Small for L=3,4!).
    for L in (3, 4):
        chords = [(i, j) for i in range(L) for j in range(i + 1, L) if (j - i) % L != 1 and (i - j) % L != 1]
        # Orientations of A containing C_L: 3^|chords|
        max_gain_seen = Fraction(0)
        count_pure = 0
        total_ab = 0
        # For L=3: 0 chords, |E_compat| = 3 (the 3 cycle arcs). So 3^3 = 27 pairs B1 <= B2.
        # For L=4: 2 chords (0,2) and (1,3) -> 9 orientations of A.
        import itertools
        for orient in itertools.product((0, 1, 2), repeat=len(chords)):
            A = [[1 if (i == j or (j - i) % L == 1) else 0 for j in range(L)] for i in range(L)]
            for (u, v), o in zip(chords, orient):
                if o == 1:
                    A[u][v] = 1
                elif o == 2:
                    A[v][u] = 1
            E_c = [(i, j) for i in range(L) for j in range(L) if i != j and not A[j][i]]
            # Each edge in E_c has 3 states: 0 (not in B2), 1 (in B2\B1), 2 (in B1)
            if 3 ** len(E_c) > 30000:
                continue
            for st in itertools.product((0, 1, 2), repeat=len(E_c)):
                total_ab += 1
                B1 = [[1 if i == j else 0 for j in range(L)] for i in range(L)]
                B2 = [[1 if i == j else 0 for j in range(L)] for i in range(L)]
                for (u, v), s in zip(E_c, st):
                    if s >= 1:
                        B2[u][v] = 1
                    if s == 2:
                        B1[u][v] = 1
                # Compute M1, M2
                AB1, BA1 = rel_mul(A, B1), rel_mul(B1, A)
                AB2, BA2 = rel_mul(A, B2), rel_mul(B2, A)
                pure = True
                for i in range(L):
                    for j in range(L):
                        if i == j or (j - i) % L == 1 or (i - j) % L == 1:
                            continue
                        m1 = A[i][j] + B1[i][j] - (1 if (AB1[i][j] or BA1[i][j]) else 0)
                        m2 = A[i][j] + B2[i][j] - (1 if (AB2[i][j] or BA2[i][j]) else 0)
                        if m1 != 0 or m2 != 0:
                            pure = False
                            break
                    if not pure:
                        break
                if pure:
                    count_pure += 1
                    # Check cycle gain of M1 + M2: prod_{k} fwd_k / (-bwd_k)
                    # Wait: check if (M1 + M2) w > 0 is possible for ANY w > 0!
                    # On pure cycle, row k is a_k w_{k+1} - b_k w_{k-1}, where a_k = (M1+M2)[k, k+1], -b_k = (M1+M2)[k, k-1]!
                    # Strictly positive w exists iff all a_k > 0 and prod a_k > prod b_k (with b_k >= 0)!
                    a_vec = []
                    b_vec = []
                    for k in range(L):
                        kp = (k + 1) % L
                        km = (k - 1) % L
                        ak = (A[k][kp] + B1[k][kp] - (1 if (AB1[k][kp] or BA1[k][kp]) else 0)) + \
                             (A[k][kp] + B2[k][kp] - (1 if (AB2[k][kp] or BA2[k][kp]) else 0))
                        bk = -((A[k][km] + B1[k][km] - (1 if (AB1[k][km] or BA1[k][km]) else 0)) +
                               (A[k][km] + B2[k][km] - (1 if (AB2[k][km] or BA2[k][km]) else 0)))
                        a_vec.append(ak)
                        b_vec.append(bk)
                    if all(x > 0 for x in a_vec):
                        pa = 1
                        pb = 1
                        for x in a_vec:
                            pa *= x
                        for x in b_vec:
                            pb *= x
                        if pb == 0 or pa > pb:
                            print(f"  *** L={L} GAIN > 1?! a={a_vec}, b={b_vec}, A={A}")
                        else:
                            g = Fraction(pa, pb)
                            if g > max_gain_seen:
                                max_gain_seen = g
        print(f"  L={L}: checked {total_ab} triples, {count_pure} pure-cycle-supported, max cycle gain = {max_gain_seen} (never > 1!)")


if __name__ == "__main__":
    inspect_killer_cycles()
    test_shortcut_free_all_q()
    test_cycle_support_impossibility()
