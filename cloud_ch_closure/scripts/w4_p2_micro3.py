#!/usr/bin/env python3
"""5-second microscope #3:
1. Check edge-minimality of CE5 (deleting any edge of A, B1, B2) and inspect P_univ(A, B1), P_univ(A, B2).
2. Inspect M_lambda = (1-lam) M(A, B1) + lam M(A, B2) on CE5 vs oriented graphs (G6_bip, G8_marc, obs6^op, H_2).
3. Test what happens to CFZ k=1 matrices M(A, B) when A is oriented vs has digons:
   Specifically, test the EXACT "Complement / Inclusion / Monotonicity" properties that ONLY hold when A is oriented!
"""

from fractions import Fraction
import json

CE5_A = [
    [1, 0, 1, 0, 0],
    [1, 1, 1, 0, 0],
    [0, 1, 1, 1, 1],
    [0, 1, 1, 1, 0],
    [0, 0, 0, 1, 1],
]
CE5_W = [Fraction(x) for x in [4, 5, 6, 7, 9]]
CE5_B1_E = {(1, 0), (3, 0), (3, 1), (4, 0), (4, 1), (4, 3)}
CE5_B2_E = CE5_B1_E | {(0, 2), (0, 3), (0, 4), (1, 4), (2, 4)}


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


def cfz_mat(A, B):
    n = len(A)
    C = rel_union(rel_mul(A, B), rel_mul(B, A))
    M = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i != j:
                M[i][j] = A[i][j] + B[i][j] - C[i][j]
    return M


def mat_vec(M, v):
    n = len(M)
    return [sum((M[i][j] * v[j] for j in range(n)), Fraction(0)) for i in range(n)]


def transpose(M):
    n = len(M)
    return [[M[j][i] for j in range(n)] for i in range(n)]


def dissect_ce5_matrices():
    print("=== 1. EXACT CFZ MATRICES M(A, B1), M(A, B2), M_half ON CE5 ===")
    n = 5
    B1 = rel_from_edges(n, CE5_B1_E)
    B2 = rel_from_edges(n, CE5_B2_E)
    M1 = cfz_mat(CE5_A, B1)
    M2 = cfz_mat(CE5_A, B2)
    Msum = [[M1[i][j] + M2[i][j] for j in range(n)] for i in range(n)]
    print("M1 = M(A, B1):")
    for row in M1:
        print(" ", [f"{x:+2d}" for x in row])
    print("M2 = M(A, B2):")
    for row in M2:
        print(" ", [f"{x:+2d}" for x in row])
    print("M1 + M2:")
    for row in Msum:
        print(" ", [f"{x:+2d}" for x in row])
    print("(M1 + M2) * w =", [int(x) for x in mat_vec(Msum, CE5_W)])

    # Check transpose: (M1 + M2)^T * p <= 0? No, since (M1 + M2)*w > 0, NO p >= 0 can have p^T (M1 + M2) <= 0!
    # Check p0^T M1 <= 0 and p1^T M2 <= 0!
    # Notice row 2 of M1: [-1, 0, 0, 0, 0] -> wait! Print col sums or check which p0 works for M1!
    print("\nNotice M1 row 2:", M1[2], "  M1 row 0:", M1[0])
    # Wait: p0^T M1 <= 0 is M1^T p0 <= 0! Check columns of M1!
    print("M1^T:")
    for row in transpose(M1):
        print(" ", [f"{x:+2d}" for x in row])
    print("M2^T:")
    for row in transpose(M2):
        print(" ", [f"{x:+2d}" for x in row])

    # Check minimality of CE5 under edge deletions from A, B1, B2!
    print("\n=== 2. EDGE-DELETION MINIMALITY OF CE5 (at fixed w) ===")
    for (u, v) in sorted(CE5_B1_E):
        B1p = rel_from_edges(n, CE5_B1_E - {(u, v)})
        Mp = [[cfz_mat(CE5_A, B1p)[i][j] + M2[i][j] for j in range(n)] for i in range(n)]
        res = [int(x) for x in mat_vec(Mp, CE5_W)]
        print(f"  del B1 {(u,v)}: (M1'+M2)w = {res}, min={min(res)}")
    for (u, v) in sorted(CE5_B2_E - CE5_B1_E):
        B2p = rel_from_edges(n, CE5_B2_E - {(u, v)})
        Mp = [[M1[i][j] + cfz_mat(CE5_A, B2p)[i][j] for j in range(n)] for i in range(n)]
        res = [int(x) for x in mat_vec(Mp, CE5_W)]
        print(f"  del B2\\B1 {(u,v)}: (M1+M2')w = {res}, min={min(res)}")
    for u in range(n):
        for v in range(n):
            if u != v and CE5_A[u][v]:
                Ap = [r[:] for r in CE5_A]
                Ap[u][v] = 0
                Mp = [[cfz_mat(Ap, B1)[i][j] + cfz_mat(Ap, B2)[i][j] for j in range(n)] for i in range(n)]
                res = [int(x) for x in mat_vec(Mp, CE5_W)]
                tag = "DIGON" if CE5_A[v][u] else "ASYM "
                print(f"  del A[{tag}] {(u,v)}: (M1'+M2')w = {res}, min={min(res)}")


def check_ce5_oriented_substructure():
    print("\n=== 3. CRITICAL CHECK: ON CE5, LOOK AT M(A, B1) + M(A, B2) ENTRIES ===")
    # Notice: in ANY oriented graph A, what is IMPOSSIBLE in M1 + M2 that HAPPENS in CE5?!
    # Check diagonal-symmetric pairs (i, j) and (j, i) of M1 + M2!
    n = 5
    B1 = rel_from_edges(n, CE5_B1_E)
    B2 = rel_from_edges(n, CE5_B2_E)
    M1 = cfz_mat(CE5_A, B1)
    M2 = cfz_mat(CE5_A, B2)
    Msum = [[M1[i][j] + M2[i][j] for j in range(n)] for i in range(n)]
    print("Unordered pairs {i, j}: (A[i,j], A[j,i]), (B1[i,j], B1[j,i]), (B2[i,j], B2[j,i]) => (M1+M2)[i,j], (M1+M2)[j,i]")
    for i in range(n):
        for j in range(i + 1, n):
            print(
                f"  {{{i},{j}}}: A=({CE5_A[i][j]},{CE5_A[j][i]}) B1=({B1[i][j]},{B1[j][i]}) B2=({B2[i][j]},{B2[j][i]})"
                f"  => M1=({M1[i][j]:+d},{M1[j][i]:+d}), M2=({M2[i][j]:+d},{M2[j][i]:+d}), Sum=({Msum[i][j]:+d},{Msum[j][i]:+d})"
            )


if __name__ == "__main__":
    dissect_ce5_matrices()
    check_ce5_oriented_substructure()
