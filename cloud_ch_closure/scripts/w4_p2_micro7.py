#!/usr/bin/env python3
"""5-second microscope #7:
1. Check whether single-vertex simultaneous (cfz_i(B1)<=0 AND cfz_i(B2)<=0) fails on fixed (A, A^2) on N3_RED/G6_bip/H_2
   or on fixed nested B1 <= B2 on obs6^op!
2. Print exact (|S|, |U1|) distribution of ALL 244 valid pure-cycle oriented triples on L = 5 to extract the all-L proof!
"""

from fractions import Fraction
import itertools
import json


def rel_mul(X, Y):
    n = len(X)
    return [[1 if any(X[i][j] and Y[j][k] for j in range(n)) else 0 for k in range(n)] for i in range(n)]


def cfz_vec(A, B, w):
    n = len(A)
    AB, BA = rel_mul(A, B), rel_mul(B, A)
    C = [[1 if (AB[i][j] or BA[i][j]) else 0 for j in range(n)] for i in range(n)]
    return [sum((w[j] * (A[i][j] + B[i][j] - C[i][j]) for j in range(n) if j != i), Fraction(0)) for i in range(n)]


def check_single_vertex_fixed_nested():
    print("=== 1. DOES SINGLE-VERTEX SIMULTANEOUS (cfz(B1)<=0 & cfz(B2)<=0) FAIL ON FIXED (A, A^2)? ===")
    # N3 = Circ(11; 1, 2, 4), w_red = [46, 50, 42, 1, 191, 106, 1, 403, 1, 78, 85]
    n = 11
    N3 = [[1 if (i == j or (j - i) % n in (1, 2, 4)) else 0 for j in range(n)] for i in range(n)]
    w_n3 = [Fraction(x) for x in [46, 50, 42, 1, 191, 106, 1, 403, 1, 78, 85]]
    N3_2 = rel_mul(N3, N3)
    v1 = cfz_vec(N3, N3, w_n3)
    v2 = cfz_vec(N3, N3_2, w_n3)
    print("N3_RED (A, A^2):")
    for i in range(n):
        print(f"  v={i:2d}: cfz(A)={int(v1[i]):+5d}, cfz(A^2)={int(v2[i]):+5d}")
    both = [i for i in range(n) if v1[i] <= 0 and v2[i] <= 0]
    print("  Simultaneous single-vertex winners on N3_RED (A, A^2):", both)

    # Check obs6^op: test ALL pairs (B1, B2) where B1 <= B2 <= A and |B2\B1| small?
    # Wait: on obs6^op, |A^o| = 15. Let's check using the known hard z* on obs6^op from w3_m1_blue_certs.json!
    with open("cloud_ch_closure/scripts/w3_m1_blue_certs.json") as f:
        certs = json.load(f)
    for key in ("G6_bip_both_fail", "H2_factT2_sep"):
        A = certs[key]["A"]
        w = [Fraction(x) for x in certs[key]["w"]]
        A2 = rel_mul(A, A)
        u1 = cfz_vec(A, A, w)
        u2 = cfz_vec(A, A2, w)
        both2 = [i for i in range(len(A)) if u1[i] <= 0 and u2[i] <= 0]
        print(f"\n{key} (A, A^2): cfz(A)={[int(x) for x in u1]}, cfz(A^2)={[int(x) for x in u2]}, both<=0: {both2}")

    # Wait! What about obs6^op with its 2-level nested witness that killed T1_only?!
    # Check w3_m1_blue_certs.json keys for obs6op!
    c = certs["obs6op_k4_and_eulerT2"]
    print("\nobs6op cert keys:", list(c.keys()))
    A_obs = c["A"]
    w_obs = [Fraction(x) for x in c["w"]]
    # Find ANY nested B1 <= B2 <= A_obs on obs6^op where NO single vertex has both <= 0!
    # Check using the 6 vertices: what if we test 2000 random nested pairs biased toward dense B2, sparse B1?
    import random
    rng = random.Random(99)
    n_o = len(A_obs)
    arcs = [(i, j) for i in range(n_o) for j in range(n_o) if i != j and A_obs[i][j]]
    found_obs = None
    for _ in range(5000):
        B1 = [[1 if i == j else 0 for j in range(n_o)] for i in range(n_o)]
        B2 = [[1 if i == j else 0 for j in range(n_o)] for i in range(n_o)]
        for (u, v) in arcs:
            r = rng.randrange(4)
            if r >= 1:
                B2[u][v] = 1
            if r == 3:
                B1[u][v] = 1
        u1 = cfz_vec(A_obs, B1, w_obs)
        u2 = cfz_vec(A_obs, B2, w_obs)
        if not any(u1[i] <= 0 and u2[i] <= 0 for i in range(n_o)):
            found_obs = (u1, u2, B1, B2)
            break
    if found_obs:
        u1, u2, _, _ = found_obs
        print("  *** FOUND NO-SINGLE-VERTEX NESTED PAIR ON obs6^op!! ***")
        print(f"    cfz(B1) = {[int(x) for x in u1]}")
        print(f"    cfz(B2) = {[int(x) for x in u2]}")
        # Check winning 2-vertex pairs!
        good = [(i, j) for i in range(n_o) for j in range(n_o)
                if u1[i] > 0 and u1[j] < 0 and u2[i] < 0 and u2[j] > 0 and u1[i] * u2[j] <= u1[j] * u2[i]]
        print(f"    Winning 2-vertex pairs (i, j): {good}")
    else:
        print("  In 5000 random nested pairs on obs6^op: EVERY SINGLE ONE had a simultaneous single-vertex winner!!")

    # WAIT A SECOND!! Check C_5 with non-uniform weights for (A, A^2)!!
    C5 = [[1 if (i == j or (j - i) % 5 == 1) else 0 for j in range(5)] for i in range(5)]
    C5_2 = rel_mul(C5, C5)
    found_c5 = None
    for _ in range(5000):
        wc = [Fraction(rng.randint(1, 30)) for _ in range(5)]
        u1 = cfz_vec(C5, C5, wc)
        u2 = cfz_vec(C5, C5_2, wc)
        if not any(u1[i] <= 0 and u2[i] <= 0 for i in range(5)):
            found_c5 = (wc, u1, u2)
            break
    if found_c5:
        wc, u1, u2 = found_c5
        print(f"\n  *** FOUND NO-SINGLE-VERTEX (A, A^2) ON C_5!! w={[int(x) for x in wc]} ***")
        print(f"    cfz(A)   = {[int(x) for x in u1]}")
        print(f"    cfz(A^2) = {[int(x) for x in u2]}")
    else:
        print("\n  On C_5 (5000 random weights): EVERY SINGLE ONE had a simultaneous single-vertex winner for (A, A^2)!!")

    # Check random C_3-free 6v graphs for (A, A^2)!
    #Wait: on C_5, w[i+1] <= w[i+2] AND w[i+1] <= w[i+3]: just take i+1 = argmin(w)!!
    # Duh! On ANY cycle C_n, i+1 = argmin(w) ALWAYS gives w[i+1] <= w[i+2] AND w[i+1] <= w[i+3]!
    # What about G6_bip with random weights?!
    A_g6 = certs["G6_bip_both_fail"]["A"]
    A_g6_2 = rel_mul(A_g6, A_g6)
    found_g6 = None
    for _ in range(5000):
        wg = [Fraction(rng.randint(1, 50)) for _ in range(6)]
        u1 = cfz_vec(A_g6, A_g6, wg)
        u2 = cfz_vec(A_g6, A_g6_2, wg)
        if not any(u1[i] <= 0 and u2[i] <= 0 for i in range(6)):
            found_g6 = (wg, u1, u2)
            break
    if found_g6:
        wg, u1, u2 = found_g6
        print(f"\n  *** FOUND NO-SINGLE-VERTEX (A, A^2) ON G6_bip!! w={[int(x) for x in wg]} ***")
        print(f"    cfz(A)   = {[int(x) for x in u1]}")
        print(f"    cfz(A^2) = {[int(x) for x in u2]}")
    else:
        print("\n  On G6_bip (5000 random weights): EVERY SINGLE ONE had a simultaneous single-vertex winner for (A, A^2)!!")


def inspect_L5_pure_cycle_distribution():
    print("\n=== 2. EXACT (|S|, |U1|) DISTRIBUTION ON L = 5 ORIENTED PURE-CYCLE TRIPLES ===")
    L = 5
    dist = {}
    samples = {}
    for orient in itertools.product((0, 1, 2), repeat=5):
        A = [[1 if (i == j or (j - i) % L == 1) else 0 for j in range(L)] for i in range(L)]
        for i, o in enumerate(orient):
            j = (i + 2) % L
            if o == 1:
                A[i][j] = 1
            elif o == 2:
                A[j][i] = 1
        free_b2_back = [i for i in range(L) if orient[i] == 0]
        for m_b2 in range(1 << len(free_b2_back)):
            B2 = [[1 if (i == j or (j - i) % L == 1) else 0 for j in range(L)] for i in range(L)]
            for i in range(L):
                if orient[i] == 0:
                    B2[i][(i + 2) % L] = 1
            for idx, i in enumerate(free_b2_back):
                if (m_b2 >> idx) & 1:
                    B2[(i + 2) % L][i] = 1
            AB2, BA2 = rel_mul(A, B2), rel_mul(B2, A)
            ok2 = True
            for i in range(L):
                if not (AB2[(i + 1) % L][i] or BA2[(i + 1) % L][i]):
                    ok2 = False
                    break
                for d in (2, 3):
                    j = (i + d) % L
                    if A[i][j] + B2[i][j] - (1 if (AB2[i][j] or BA2[i][j]) else 0) != 0:
                        ok2 = False
                        break
                if not ok2:
                    break
            if not ok2:
                continue
            b2_edges = [(i, j) for i in range(L) for j in range(L) if i != j and B2[i][j]]
            for m1 in range(1 << len(b2_edges)):
                B1 = [[1 if i == j else 0 for j in range(L)] for i in range(L)]
                for idx, (u, v) in enumerate(b2_edges):
                    if (m1 >> idx) & 1:
                        B1[u][v] = 1
                AB1, BA1 = rel_mul(A, B1), rel_mul(B1, A)
                ok1 = True
                for i in range(L):
                    for d in (2, 3):
                        j = (i + d) % L
                        if A[i][j] + B1[i][j] - (1 if (AB1[i][j] or BA1[i][j]) else 0) != 0:
                            ok1 = False
                            break
                    if not ok1:
                        break
                if not ok1:
                    continue
                S_cnt = sum(B1[i][(i + 1) % L] for i in range(L))
                U1_cnt = sum(1 for i in range(L) if (AB1[(i + 1) % L][i] or BA1[(i + 1) % L][i]))
                key = (S_cnt, U1_cnt)
                dist[key] = dist.get(key, 0) + 1
                if key not in samples:
                    samples[key] = (orient, [e for idx, e in enumerate(b2_edges) if (m1 >> idx) & 1])
    for k in sorted(dist):
        print(f"  (|S|={k[0]}, |U1|={k[1]}): count={dist[k]:3d}, sample orient={samples[k][0]}, B1={samples[k][1]}")


if __name__ == "__main__":
    check_single_vertex_fixed_nested()
    inspect_L5_pure_cycle_distribution()
