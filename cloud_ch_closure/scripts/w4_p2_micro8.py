#!/usr/bin/env python3
"""5-second microscope #8:
Verify exact matrix/sign algebra of Theorem 2a (Full Sp_{2d} Gauge Equivalence for Gamma and Lambda)
over exact finite field F_p (p = 10007) for d = 2, 3!
"""

import random

P = 10007


def mat_mul(A, B):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) % P for j in range(n)] for i in range(n)]


def mat_add(A, B):
    n = len(A)
    return [[(A[i][j] + B[i][j]) % P for j in range(n)] for i in range(n)]


def mat_sub(A, B):
    n = len(A)
    return [[(A[i][j] - B[i][j]) % P for j in range(n)] for i in range(n)]


def mat_scale(c, A):
    n = len(A)
    return [[(c * A[i][j]) % P for j in range(n)] for i in range(n)]


def mat_tr(A):
    return sum(A[i][i] for i in range(len(A))) % P


def rand_mat(rng, n):
    return [[rng.randrange(P) for _ in range(n)] for _ in range(n)]


def mat_inv_small(M):
    d = len(M)
    A = [row[:] + [1 if i == j else 0 for j in range(d)] for i, row in enumerate(M)]
    for col in range(d):
        piv = next(r for r in range(col, d) if A[r][col] % P != 0)
        A[col], A[piv] = A[piv], A[col]
        invp = pow(A[col][col], P - 2, P)
        A[col] = [(x * invp) % P for x in A[col]]
        for r in range(d):
            if r != col and A[r][col] != 0:
                f = A[r][col]
                A[r] = [(A[r][c] - f * A[col][c]) % P for c in range(2 * d)]
    return [row[d:] for row in A]


def test_sp_gauge():
    rng = random.Random(202708)
    inv2 = pow(2, P - 2, P)
    n = 4
    # 1. Test ALL d = 2, 3 for general invertible M and skew Gamma!
    # Bracket: [x, y]_{M, Gamma} = sum_{j,k} M[j][k] (X_j Y'_k - Y_k X'_j) + sum_{j,k} Gamma[j][k] X_j X'_k
    #Wait: check whether Gamma[j][k] X_j X'_k is alternating in trace!
    # tr(sum_{j,k} Gamma[j][k] X_j X'_k) = tr(sum_{j,k} Gamma[j][k] X'_k X_j)
    #   = tr(sum_{j,k} Gamma[k][j] X'_j X_k) = -tr(sum_{j,k} Gamma[j][k] X'_j X_k) when Gamma^T = -Gamma!
    # YES! Wait: check at the MATRIX bracket level [x, y]_{M, Gamma}:
    #   If we want [S(x), S(y)]_{I_d, 0} == [x, y]_{M, Gamma} at the MATRIX bracket level (not just trace!),
    #   let's check!
    #   Let Xtilde_k = sum_j M[j][k] X_j  (i.e. Xtilde = M^T X)
    #   Let Ytilde_k = Y_k + sum_j C[k][j] X_j  (i.e. Ytilde = Y + C X)
    #   Then:
    #   sum_k (Xtilde_k Ytilde'_k - Ytilde_k Xtilde'_k)
    #   = sum_{j,k} M[j][k] (X_j Y'_k - Y_k X'_j)
    #     + sum_{j,k,l} M[j][k] C[k][l] X_j X'_l - sum_{j,k,l} C[k][l] M[j][k] X_l X'_j
    #   = sum_{j,k} M[j][k] (X_j Y'_k - Y_k X'_j)
    #     + sum_{j,l} ((M C)[j][l] - (M C)[l][j]) X_j X'_l  !!
    #   WHOA!! Look at that:
    #   The matrix coefficient of X_j X'_l is (M C - (M C)^T)[j][l]!!
    #   If we choose C = (1/2) * M^{-1} * Gamma (where Gamma^T = -Gamma), then:
    #   M C = (1/2) Gamma, and (M C)^T = (1/2) Gamma^T = -(1/2) Gamma!
    #   So M C - (M C)^T = (1/2) Gamma - (-(1/2) Gamma) = Gamma **IDENTICALLY AT THE MATRIX BRACKET LEVEL!!**
    #   NOT JUST TRACE — THE ENTIRE MATRIX BRACKET [S(x), S(y)]_{I_d} == [x, y]_{M, Gamma} IDENTICALLY!!
    for d in (2, 3):
        # Random invertible M and skew Gamma
        M = [[rng.randrange(1, 50) for _ in range(d)] for _ in range(d)]
        Minv = mat_inv_small(M)
        Gamma = [[0] * d for _ in range(d)]
        for i in range(d):
            for j in range(i + 1, d):
                g = rng.randrange(1, 50)
                Gamma[i][j] = g
                Gamma[j][i] = (-g) % P
        # C = inv2 * Minv * Gamma
        C = [[(inv2 * sum(Minv[i][k] * Gamma[k][j] for k in range(d))) % P for j in range(d)] for i in range(d)]
        # Test on random X, Y, X', Y'
        X = [rand_mat(rng, n) for _ in range(d)]
        Y = [rand_mat(rng, n) for _ in range(d)]
        Xp = [rand_mat(rng, n) for _ in range(d)]
        Yp = [rand_mat(rng, n) for _ in range(d)]

        # LHS: [x, y]_{M, Gamma}
        lhs = [[0] * n for _ in range(n)]
        for j in range(d):
            for k in range(d):
                if M[j][k]:
                    term = mat_sub(mat_mul(X[j], Yp[k]), mat_mul(Y[k], Xp[j]))
                    lhs = mat_add(lhs, mat_scale(M[j][k], term))
                if Gamma[j][k]:
                    term = mat_mul(X[j], Xp[k])
                    lhs = mat_add(lhs, mat_scale(Gamma[j][k], term))

        # Transform S(X, Y) = (M^T X, Y + C X)
        def transform(Xv, Yv):
            Xt = [[[0] * n for _ in range(n)] for _ in range(d)]
            Yt = [[[0] * n for _ in range(n)] for _ in range(d)]
            for k in range(d):
                for j in range(d):
                    Xt[k] = mat_add(Xt[k], mat_scale(M[j][k], Xv[j]))
                Yt[k] = [row[:] for row in Yv[k]]
                for j in range(d):
                    Yt[k] = mat_add(Yt[k], mat_scale(C[k][j], Xv[j]))
            return Xt, Yt

        Xt, Yt = transform(X, Y)
        Xpt, Ypt = transform(Xp, Yp)
        rhs = [[0] * n for _ in range(n)]
        for k in range(d):
            rhs = mat_add(rhs, mat_sub(mat_mul(Xt[k], Ypt[k]), mat_mul(Yt[k], Xpt[k])))

        assert lhs == rhs, f"MATRIX BRACKET MISMATCH for d={d}!"
        print(f"  [PASS] d={d} Full (M, Gamma) MATRIX-BRACKET Gauge Equivalence: [S(x), S(y)]_{{I_d}} == [x, y]_{{M, Gamma}} IDENTICALLY!")

    # 2. Now test d = 2 with BOTH Gamma AND Lambda (when B_0 = A <= B_1)!
    # Bracket [x, y]_{I_2, Lambda} = X0 Y0' - Y0 X0' + X1 Y1' - Y1 X1' + lam * (Y0 Y1' - Y1 Y0')
    # Transform T_lam(X0, X1, Y0, Y1) = (X0 - (lam/2) Y1? NO! Y1 is in B1, NOT A!
    # Wait: ONLY Y0 is in A! So shift X1 -> X1 + c Y0!
    # Compute: (X0 Y0' - Y0 X0') + ((X1 + c Y0) Y1' - Y1 (X1' + c Y0'))
    #   = (X0 Y0' - Y0 X0') + (X1 Y1' - Y1 X1') + c (Y0 Y1' - Y1 Y0')!!
    # OH!! EVEN WITHOUT 1/2 (WORKS IN CHARACTERISTIC 2 TOO!!): c = lam directly!!
    # Wait: check X1 -> X1 + lam * Y0!
    # Does it work for ALL d >= 2 when B_0 = A <= B_1 <= ... <= B_{d-1} and Lambda is supported on row/col 0?!
    # YES! Wait: (X_k + lam_k Y_0) Y_k' - Y_k (X_k' + lam_k Y_0') = X_k Y_k' - Y_k X_k' + lam_k (Y_0 Y_k' - Y_k Y_0')!
    # Even better, for d = 2, EVERY skew 2x2 Lambda is [[0, lam], [-lam, 0]], which ONLY has (0, 1) and (1, 0)!!
    # So for d = 2 with B_0 = A <= B_1, T_lam(X0, X1, Y0, Y1) = (X0, X1 + lam * Y0, Y0, Y1)
    #   preserves X = M(A)^2 + M(A) + M(B1) AND gives [T_lam(x), T_lam(y)]_{I_2} == [x, y]_{I_2, Lambda}
    #   OVER EVERY FIELD K (INCLUDING CHAR 2)!!
    lam = 37
    X = [rand_mat(rng, n) for _ in range(2)]
    Y = [rand_mat(rng, n) for _ in range(2)]
    Xp = [rand_mat(rng, n) for _ in range(2)]
    Yp = [rand_mat(rng, n) for _ in range(2)]
    lhs2 = mat_add(
        mat_add(mat_sub(mat_mul(X[0], Yp[0]), mat_mul(Y[0], Xp[0])),
                mat_sub(mat_mul(X[1], Yp[1]), mat_mul(Y[1], Xp[1]))),
        mat_scale(lam, mat_sub(mat_mul(Y[0], Yp[1]), mat_mul(Y[1], Yp[0]))),
    )
    Xt1 = mat_add(X[1], mat_scale(lam, Y[0]))
    Xpt1 = mat_add(Xp[1], mat_scale(lam, Yp[0]))
    rhs2 = mat_add(
        mat_sub(mat_mul(X[0], Yp[0]), mat_mul(Y[0], Xp[0])),
        mat_sub(mat_mul(Xt1, Yp[1]), mat_mul(Y[1], Xpt1)),
    )
    assert lhs2 == rhs2, "d=2 Lambda gauge mismatch!"
    print("  [PASS] d=2 (B_0 = A <= B_1) Skew-Lambda MATRIX-BRACKET Gauge Equivalence (char-FREE!): [T_lam(x), T_lam(y)]_{I_2} == [x, y]_{I_2, Lambda} IDENTICALLY!")


if __name__ == "__main__":
    test_sp_gauge()
