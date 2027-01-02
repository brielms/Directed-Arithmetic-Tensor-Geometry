#!/usr/bin/env python3
"""5-second microscope #6:
1. Check L = 5 pure-cycle-supported oriented triples (A, B1, B2) (generalizing L=3,4 where max cycle gain was 1!).
2. Check exact properties of pure-cycle-supported oriented (A, B1, B2) when |S| vs |U1|.
3. Check a super-clean structural test on ALL 1024 tournaments on n=5 and random n=6..8 oriented graphs:
   Does Nested2-CFZ (for fixed B1 <= B2) ALWAYS have a 2-vertex (or 1-vertex) support p in K(B1) cap K(B2)
   where the two vertices i, j are connected by an A-arc (or B2-arc)?!
"""

from fractions import Fraction
import itertools
import random


def rel_mul(X, Y):
    n = len(X)
    return [[1 if any(X[i][j] and Y[j][k] for j in range(n)) else 0 for k in range(n)] for i in range(n)]


def check_L5_pure_cycle():
    print("=== 1. CHECK L = 5 ORIENTED PURE-CYCLE-SUPPORTED (A, B1, B2) ===")
    # On L = 5, directed cycle 0 -> 1 -> 2 -> 3 -> 4 -> 0.
    # For M_1, M_2 to be supported on C U C^T with U_2 = Z_5 and C <= B_2:
    # From our Oriented Reverse-Covering Lemma:
    #   For EVERY k in Z_5, (k+1, k) in C(B_2) MUST have witness x in {k+2, k-1} (otherwise chord M_2 = -1!).
    #   That means for EVERY k in Z_5: EITHER (k+2, k) in B_2 OR (k+1, k-1) in B_2!
    #   Wait: (k+2, k) is a step -2 (mod 5), which is step +3 (mod 5)!
    #   So ALL backward witnesses of C(B_2) are step-3 chords (k+2, k) in B_2!
    #   AND for each k in U_1: EITHER (k+2, k) in B_1 (giving k, k+1 in U_1) OR (k+1, k-1) in B_1 (giving k-1, k in U_1)!
    # Let's check ALL 3^5 = 243 orientations of the 5 chords of C_5 in A, and search for ANY B1 <= B2 with
    # pure cycle support and |S| > |U_1| (with U_2 = Z_5 and C <= B_2)!
    L = 5
    chords_u = [(i, (i + 2) % L) for i in range(L)]  # 5 undirected chords: {i, i+2}
    # Wait: for C <= B_2, the 5 cycle arcs (i, i+1) are in B_2, and their reverses (i+1, i) are NOT in B_2 (compat with A).
    # For each chord {i, i+2}, there are two directed pairs: (i, i+2) [+2] and (i+2, i) [-2 = +3].
    # Since |U_1| <= 4 and |S| >= 1, let's iterate over all 243 chord orientations of A,
    # and for each A, all subsets S subset Z_5 (32 choices for B1 on C),
    # and all assignments of B1, B2 on the 10 directed chord pairs!
    # Wait: 10 directed chord pairs is 3^10 = 59049 -> too big x 243, let's prune using M_1(chord)=0 & M_2(chord)=0!
    # Look! On any chord (u, v) with A[u][v] == 1:
    #   Since A is oriented, A[v][u] = 0, so (v, u) CANNOT be in B_2!
    #   AND for M_2(u, v) == 0: since A[u][v] = 1, we MUST have B_2[u][v] = 0 (hence B_1[u][v] = 0)!
    #   (Because if B_2[u][v] = 1, then A+B_2-C_2 = 1+1-1 = +1 != 0!!)
    #   AND for M_2(v, u) == 0: since A[v][u] = B_2[v][u] = 0, we MUST have (v, u) NOT in C(B_2)!!
    #   WAIT A SECOND!! STOP!! CHECK THAT!!
    #   If A[u][v] = 1 for a chord (u, v):
    #     - If (u, v) = (k, k+2) [step +2]:
    #       Then (k, k+1) in B_2 and (k+1, k+2) in A => (k, k+2) in C(B_2) (fine, A[k][k+2]=1).
    #       What about (k+2, k)? Since A[k][k+2] = 1, (k+2, k) NOT in B_2!
    #       Can (k+2, k) be in C(B_2)? If (k+2, k+3) in B_2 and (k+3, k) in A... wait.
    #     - Even better: if A[u][v] = 1, BOTH (u, v) and (v, u) are FORCED to have B_1 = B_2 = 0!!
    #   What if A[u][v] = A[v][u] = 0 (non-edge chord)?
    #     - For (k, k+2) [step +2]: since C <= B_2, k ->_{B_2} k+1 ->_A k+2 puts (k, k+2) in C(B_2)!
    #       Since A[k][k+2] = 0 and M_2(k, k+2) = 0, WE ARE FORCED TO HAVE B_2[k][k+2] = 1!!
    #     - So on every non-edge chord {k, k+2}, B_2[k][k+2] = 1 is FORCED!
    #   That leaves ONLY at most 10 bits (5 for B_2[-2] and 5 for B_1[+2], 5 for B_1[-2]) — let's check cleanly by recursion!
    hits = 0
    pure_count = 0
    checked_A = 0
    for orient in itertools.product((0, 1, 2), repeat=5):
        # orient[i] for {i, i+2}: 0 = none, 1 = i->i+2, 2 = (i+2)->i
        A = [[1 if (i == j or (j - i) % L == 1) else 0 for j in range(L)] for i in range(L)]
        for i, o in enumerate(orient):
            j = (i + 2) % L
            if o == 1:
                A[i][j] = 1
            elif o == 2:
                A[j][i] = 1
        checked_A += 1
        # Determine forced/free chord vars for B2:
        # On cycle: B2[i][i+1] = 1, B2[i+1][i] = 0.
        # On chord (i, i+2): if A[i][i+2]=1 or A[i+2][i]=1 => B2[i][i+2]=0; else B2[i][i+2]=1 (FORCED!).
        # On chord (i+2, i): if A[i][i+2]=1 or A[i+2][i]=1 => B2[i+2][i]=0; else FREE (0 or 1)!
        free_b2_back = [i for i in range(L) if orient[i] == 0]
        # Check U2 = Z_5 quickly: for each k, need (k+2, k) in B2 OR (k+1, k-1) in B2!
        # Wait: (k+2, k) is back-chord index k; (k+1, k-1) is back-chord index (k-1)%5!
        for m_b2 in range(1 << len(free_b2_back)):
            B2 = [[1 if (i == j or (j - i) % L == 1) else 0 for j in range(L)] for i in range(L)]
            for i in range(L):
                if orient[i] == 0:
                    B2[i][(i + 2) % L] = 1
            for idx, i in enumerate(free_b2_back):
                if (m_b2 >> idx) & 1:
                    B2[(i + 2) % L][i] = 1
            # Check M2 on all chords and U2 = Z_5
            AB2, BA2 = rel_mul(A, B2), rel_mul(B2, A)
            ok2 = True
            for i in range(L):
                # backward cycle arc must be in C2
                if not (AB2[(i + 1) % L][i] or BA2[(i + 1) % L][i]):
                    ok2 = False
                    break
                # chords must have M2 == 0
                for d in (2, 3):
                    j = (i + d) % L
                    m2 = A[i][j] + B2[i][j] - (1 if (AB2[i][j] or BA2[i][j]) else 0)
                    if m2 != 0:
                        ok2 = False
                        break
                if not ok2:
                    break
            if not ok2:
                continue
            # Now enumerate ALL B1 <= B2! How many edges in B2? At most 5 + 5 + 5 = 15, actually check how many valid B2 exist first!
            b2_edges = [(i, j) for i in range(L) for j in range(L) if i != j and B2[i][j]]
            # Prune: for B1 <= B2, any (i, i+2) in B2 has A=0, so B1[i][i+2] = 1 iff (i, i+2) in C(B1) or chosen.
            # Actually let's count how many valid (A, B2) pass ok2!
            # We'll test all B1 <= B2 by bitmask if <= 14 edges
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
                        m1v = A[i][j] + B1[i][j] - (1 if (AB1[i][j] or BA1[i][j]) else 0)
                        if m1v != 0:
                            ok1 = False
                            break
                    if not ok1:
                        break
                if not ok1:
                    continue
                pure_count += 1
                S_cnt = sum(B1[i][(i + 1) % L] for i in range(L))
                U1_cnt = sum(1 for i in range(L) if (AB1[(i + 1) % L][i] or BA1[(i + 1) % L][i]))
                if S_cnt > U1_cnt:
                    hits += 1
                    print(f"  *** L=5 HIT!! |S|={S_cnt} > |U1|={U1_cnt}, orient={orient}, B1={b2_edges}, m1={m1}")
    print(f"  L=5 exhaustive (all {checked_A} chord orientations of A): {pure_count} valid pure-cycle triples, hits with |S| > |U1|: {hits}")


def check_2vertex_arc_coupling():
    print("\n=== 2. TEST 2-VERTEX SUPPORT ANATOMY OF K(B1) cap K(B2) ON ORIENTED GRAPHS ===")
    # On obs6^op, G6_bip, H_2, and random n=6..7 oriented graphs:
    # Given a nested pair B1 <= B2, when NO single vertex i has both cfz(B1)_i <= 0 and cfz(B2)_i <= 0,
    # check if there ALWAYS exists a winning 2-vertex pair (i, j) that is ADJACENT in A (or B2)!
    import json
    with open("cloud_ch_closure/scripts/w3_m1_blue_certs.json") as f:
        certs = json.load(f)
    rng = random.Random(202707)
    for name, key in [("obs6^op", "obs6op_k4_and_eulerT2"), ("G6_bip", "G6_bip_both_fail"), ("H_2", "H2_factT2_sep")]:
        A = certs[key]["A"]
        w = [Fraction(x) for x in certs[key]["w"]]
        n = len(A)
        E_c = [(i, j) for i in range(n) for j in range(n) if i != j and not A[j][i]]
        no_single = 0
        adj_A_pair = 0
        non_adj_only = 0
        for _ in range(300):
            B1 = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
            B2 = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
            for (u, v) in E_c:
                r = rng.randrange(3)
                if r >= 1:
                    B2[u][v] = 1
                if r == 2:
                    B1[u][v] = 1
            AB1, BA1 = rel_mul(A, B1), rel_mul(B1, A)
            AB2, BA2 = rel_mul(A, B2), rel_mul(B2, A)
            v1 = [sum((w[j] * (A[i][j] + B1[i][j] - (1 if (AB1[i][j] or BA1[i][j]) else 0)) for j in range(n) if j != i), Fraction(0)) for i in range(n)]
            v2 = [sum((w[j] * (A[i][j] + B2[i][j] - (1 if (AB2[i][j] or BA2[i][j]) else 0)) for j in range(n) if j != i), Fraction(0)) for i in range(n)]
            if any(v1[i] <= 0 and v2[i] <= 0 for i in range(n)):
                continue
            no_single += 1
            # Find all pairs (i, j) with K(B1) cap K(B2) nonempty on {i, j}:
            # i.e. v1[i] > 0 > v1[j] and v2[i] < 0 < v2[j] and v1[i]*v2[j] <= v1[j]*v2[i]
            good_pairs = []
            for i in range(n):
                for j in range(n):
                    if v1[i] > 0 and v1[j] < 0 and v2[i] < 0 and v2[j] > 0:
                        if v1[i] * v2[j] <= v1[j] * v2[i]:
                            good_pairs.append((i, j))
            assert good_pairs, f"COUNTEREXAMPLE TO NESTED2-CFZ ON {name}?! v1={v1}, v2={v2}"
            if any(A[i][j] or A[j][i] for i, j in good_pairs):
                adj_A_pair += 1
            else:
                non_adj_only += 1
        print(f"  {name}: 300 random nested pairs -> no_single={no_single}, adj_A_pair={adj_A_pair}, non_adj_only={non_adj_only}")


if __name__ == "__main__":
    check_L5_pure_cycle()
    check_2vertex_arc_coupling()
