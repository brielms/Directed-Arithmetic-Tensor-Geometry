#!/usr/bin/env python3
"""5-second microscope #1:
1. Exact dissection of CE5 (why digons break Nested2-CFZ).
2. Test of K(B1) cap K(B2) on CE5 and on oriented graphs (incl. single-digon variants of CE5).
3. Test of Nested-Triple / Coupled-Extension BCCT (Mechanism 1) on C_4, obs6, G6_bip.
"""

from fractions import Fraction
import itertools

# --- CE5 from UniversalCoupledCFZ.lean ---
CE5_A = [
    [1, 0, 1, 0, 0],
    [1, 1, 1, 0, 0],
    [0, 1, 1, 1, 1],
    [0, 1, 1, 1, 0],
    [0, 0, 0, 1, 1],
]
CE5_W = [Fraction(x) for x in [4, 5, 6, 7, 9]]
CE5_B1_EDGES = {(1, 0), (3, 0), (3, 1), (4, 0), (4, 1), (4, 3)}
CE5_B2_EXTRA = {(0, 2), (0, 3), (0, 4), (1, 4), (2, 4)}


def rel_from_edges(n, edges):
    M = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for u, v in edges:
        M[u][v] = 1
    return M


def rel_mul(X, Y):
    n = len(X)
    return [[1 if any(X[i][j] and Y[j][k] for j in range(n)) else 0 for k in range(n)] for i in range(n)]


def rel_union(X, Y):
    n = len(X)
    return [[1 if (X[i][j] or Y[i][j]) else 0 for j in range(n)] for i in range(n)]


def is_compat(A, B):
    n = len(A)
    for i in range(n):
        if not B[i][i]:
            return False
        for j in range(n):
            if i != j and A[i][j] and B[j][i]:
                return False
    return True


def cfz_vec(A, B, w):
    n = len(A)
    C = rel_union(rel_mul(A, B), rel_mul(B, A))
    res = []
    for i in range(n):
        v = Fraction(0)
        for j in range(n):
            if j != i:
                if A[i][j]:
                    v += w[j]
                if B[i][j]:
                    v += w[j]
                if C[i][j]:
                    v -= w[j]
        res.append(v)
    return res, C


def dissect_ce5():
    print("=== 1. EXACT DISSECTION OF CE5 ===")
    n = 5
    B1 = rel_from_edges(n, CE5_B1_EDGES)
    B2 = rel_from_edges(n, CE5_B1_EDGES | CE5_B2_EXTRA)
    assert is_compat(CE5_A, B1) and is_compat(CE5_A, B2)
    v1, C1 = cfz_vec(CE5_A, B1, CE5_W)
    v2, C2 = cfz_vec(CE5_A, B2, CE5_W)
    avg = [(v1[i] + v2[i]) / 2 for i in range(n)]
    print("w       =", [int(x) for x in CE5_W])
    print("cfz(B1) =", [int(x) for x in v1])
    print("cfz(B2) =", [int(x) for x in v2])
    print("avg     =", [str(x) for x in avg])
    print("B1 + B2 =", [int(v1[i] + v2[i]) for i in range(n)])

    # Check K(B1) cap K(B2): in 2D, vectors (v1[i], v2[i])
    print("\nPoints (cfz(B1)_i, cfz(B2)_i):")
    for i in range(n):
        print(f"  v={i}: ({int(v1[i]):+3d}, {int(v2[i]):+3d})  w={int(CE5_W[i])}")

    # Check why no lambda_1, lambda_2 > 0? No, lambda=(1/2, 1/2) gives ALL > 0!
    # Check ALL pairs of vertices i,j: where does the segment cross the axes?
    # Notice: v=0 has (-11, +12)? Let's see actual values!
    print("\nCheck digon-removal sensitivity on CE5 (orienting each digon 1<->2, 2<->3):")
    # Digons are (1,2),(2,1) and (2,3),(3,2)
    for d1 in [(1, 0), (0, 1), (0, 0), (1, 1)]:
        for d2 in [(1, 0), (0, 1), (0, 0), (1, 1)]:
            A2 = [row[:] for row in CE5_A]
            A2[1][2], A2[2][1] = d1
            A2[2][3], A2[3][2] = d2
            # Check if B1, B2 remain compatible!
            c1 = is_compat(A2, B1)
            c2 = is_compat(A2, B2)
            r1, _ = cfz_vec(A2, B1, CE5_W)
            r2, _ = cfz_vec(A2, B2, CE5_W)
            s = [int(r1[i] + r2[i]) for i in range(n)]
            digons = sum(1 for i in range(n) for j in range(i + 1, n) if A2[i][j] and A2[j][i])
            if min(s) > 0:
                print(f"  *** VIOLATION with digons={digons}, d1={d1}, d2={d2}: compat=({c1},{c2}), sum={s}")
            else:
                print(f"      ok        with digons={digons}, d1={d1}, d2={d2}: compat=({c1},{c2}), sum={s}, min={min(s)}")


def check_ce5_one_digon_all_pairs():
    print("\n=== 2. CHECK ONE-DIGON VARIANTS OF CE5 FOR ANY NESTED PAIR (B1 <= B2) ===")
    # On CE5 with only ONE digon (delete (2,1) or (1,2) or (2,3) or (3,2)), check if
    # ANY nested B1 <= B2 with w = CE5_W has cfz(B1) + cfz(B2) > 0?
    # Better: check UniversalCoupledCFZ via checking if there exists p >= 0 with Hall flow?
    # Even simpler: check on CE5_A directly what happens to the exact covering graph Gamma!
    n = 5
    E_compat = [(a, b) for a in range(n) for b in range(n) if a != b and CE5_A[b][a] == 0]
    print(f"CE5 E_compat ({len(E_compat)}): {E_compat}")
    A_arcs = [(a, b) for a in range(n) for b in range(n) if a != b and CE5_A[a][b] == 1]
    A_asym = [(a, b) for a, b in A_arcs if CE5_A[b][a] == 0]
    A_sym = [(a, b) for a, b in A_arcs if CE5_A[b][a] == 1]
    print(f"CE5 A_asym ({len(A_asym)}): {A_asym}")
    print(f"CE5 A_sym  ({len(A_sym)}): {A_sym}")
    print(f"B1\\Delta   ({len(CE5_B1_EDGES)}): {sorted(CE5_B1_EDGES)}")
    print(f"(B2\\B1)    ({len(CE5_B2_EXTRA)}): {sorted(CE5_B2_EXTRA)}")
    print("Note: B1 edges in A?", [e for e in sorted(CE5_B1_EDGES) if CE5_A[e[0]][e[1]]])
    print("Note: (B2\\B1) edges in A?", [e for e in sorted(CE5_B2_EXTRA) if CE5_A[e[0]][e[1]]])
    print("Note: A_asym edges NOT in B2:", [e for e in A_asym if e not in (CE5_B1_EDGES | CE5_B2_EXTRA)])
    # Check opposite pairs in B2:
    B2e = CE5_B1_EDGES | CE5_B2_EXTRA
    opp = [(u, v) for (u, v) in sorted(B2e) if u < v and (v, u) in B2e]
    print("Opposite pairs inside B2:", opp)


def check_c4_and_obs6_bcct_nested():
    print("\n=== 3. MECHANISM 1 CHECK: GENERAL (A, B) WITH A <= B IN ASYMTWORELBCCT ===")
    # Check on C_4 with A_1 = A, A_2 = A^2, S_1 = A, S_2 = A^2:
    # We ALREADY know Theorem M3-Blue-1 proves Phi_w(R1, R2) <= Phi_w(H1, H2) for ALL locally sat (H1, H2) in Ext(A, A^2)!
    # Let's check for C_4: is (R1 A, R2 A^2) compatible? And what about (R1 A^2, R2 A)?
    n = 4
    A = [[1 if (i == j or (j - i) % n == 1) else 0 for j in range(n)] for i in range(n)]
    B = rel_mul(A, A)
    # Enumerate ALL (H1, H2) in Ext(A, B) on C_4 (small!)
    # Compatible with A: (u,v) can be in H2 only if not A[v][u].
    # Compatible with B: (u,v) can be in H1 only if not B[v][u].
    free1 = [(u, v) for u in range(n) for v in range(n) if u != v and not A[u][v] and not B[v][u]]
    free2 = [(u, v) for u in range(n) for v in range(n) if u != v and not B[u][v] and not A[v][u]]
    print(f"On C_4: free1={free1}, free2={free2}")
    # Wait! On C_4, A^2 is ALREADY maximal against A (since C_4 is saturated)!
    # Let's test on C_5 (girth 5, non-saturated)!
    n = 5
    A5 = [[1 if (i == j or (j - i) % n == 1) else 0 for j in range(n)] for i in range(n)]
    B5 = rel_mul(A5, A5)
    free1_5 = [(u, v) for u in range(n) for v in range(n) if u != v and not A5[u][v] and not B5[v][u]]
    free2_5 = [(u, v) for u in range(n) for v in range(n) if u != v and not B5[u][v] and not A5[v][u]]
    print(f"On C_5: |free1|={len(free1_5)}, |free2|={len(free2_5)}")
    # Test random maximal (H1, H2) in Ext(A5, B5)
    def left_res(S, H):
        m = len(S)
        R = [[0] * m for _ in range(m)]
        for v in range(m):
            for y in range(m):
                if y == v or all(H[u][y] for u in range(m) if S[u][v]):
                    R[v][y] = 1
        return R

    import random
    rng = random.Random(42)
    fail_R1A_R2B = 0
    fail_R1B_R2A = 0
    fail_R1A_R2A_incl = 0
    trials = 200
    for _ in range(trials):
        H1 = [r[:] for r in A5]
        H2 = [r[:] for r in B5]
        pairs = [(u, v) for u in range(n) for v in range(n) if u != v]
        rng.shuffle(pairs)
        for u, v in pairs:
            if H1[u][v] or H2[v][u]:
                continue
            if rng.randrange(2) == 0:
                H1[u][v] = 1
            else:
                H2[v][u] = 1
        assert is_compat(H1, H2)
        R1 = left_res(A5, H1)
        R2 = left_res(B5, H2)
        # Check (R1 A, R2 B)
        if not is_compat(rel_mul(R1, A5), rel_mul(R2, B5)):
            fail_R1A_R2B += 1
        # Check (R1 B, R2 A)
        if not is_compat(rel_mul(R1, B5), rel_mul(R2, A5)):
            fail_R1B_R2A += 1
        # Check B <= R2 A
        R2A = rel_mul(R2, A5)
        if any(B5[u][v] and not R2A[u][v] for u in range(n) for v in range(n)):
            fail_R1A_R2A_incl += 1
    print(f"On C_5 ({trials} maximal pairs in Ext(A, A^2), R1=A\\H1, R2=B\\H2):")
    print(f"  (R1 A, R2 B) compat failures: {fail_R1A_R2B}/{trials}")
    print(f"  (R1 B, R2 A) compat failures: {fail_R1B_R2A}/{trials}")
    print(f"  B <= R2 A failures:           {fail_R1A_R2A_incl}/{trials}")


if __name__ == "__main__":
    dissect_ce5()
    check_ce5_one_digon_all_pairs()
    check_c4_and_obs6_bcct_nested()
