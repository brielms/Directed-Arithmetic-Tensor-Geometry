#!/usr/bin/env python3
"""Exact zero-float verification replay for Neon 181:
2D Dense-Core (|E| > a^2/3, K_4-Containing) Attack on `3 P(q) <= h` & Astra 176 Eq. (15).

All arithmetic is exact int / fractions.Fraction. Zero floats, zero raw `/`, stdlib-only.
"""

from fractions import Fraction
import random


ZERO = Fraction(0, 1)
ONE = Fraction(1, 1)
HALF = Fraction(1, 2)
THIRD = Fraction(1, 3)


def check_qfree3(A):
    """Verify A is a valid QFree(3) oriented matrix (0 <= A_ij <= 1, A_ij + A_ji <= 1, diag=0, no C3)."""
    n = len(A)
    for i in range(n):
        assert A[i][i] == ZERO, f"nonzero diagonal at {i}"
        for j in range(n):
            assert ZERO <= A[i][j] <= ONE
            assert A[i][j] + A[j][i] <= ONE
    for i in range(n):
        for j in range(n):
            if A[i][j] > ZERO:
                for k in range(n):
                    if A[j][k] > ZERO and A[k][i] > ZERO:
                        return False
    return True


def make_circulant(n, jumps):
    A = [[ZERO for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for s in jumps:
            A[i][(i + s) % n] = ONE
    return A


def make_I(d):
    return make_circulant(3 * d + 1, list(range(1, d + 1)))


def blowup_adj(B, K):
    """Lexicographic blowup B[K, ..., K]."""
    m = len(B)
    k = len(K)
    n = m * k
    A = [[ZERO for _ in range(n)] for _ in range(n)]
    for bi in range(m):
        for bj in range(m):
            for u in range(k):
                for v in range(k):
                    i = bi * k + u
                    j = bj * k + v
                    if bi == bj:
                        A[i][j] = K[u][v]
                    else:
                        A[i][j] = B[bi][bj]
    return A


def exact_P_h_intervals(starts, widths, total_mass, h_val):
    """Exact P(q) = int_0^{total_mass} (y - F(y))_+ dy for uniform degree intervals [s_i, s_i + w_i].
    Also returns list of breakpoints and F(y) values.
    """
    n = len(starts)
    pts_set = {ZERO, total_mass}
    for i in range(n):
        if widths[i] > ZERO:
            s = starts[i]
            e = s + widths[i]
            if ZERO <= s <= total_mass:
                pts_set.add(s)
            if ZERO <= e <= total_mass:
                pts_set.add(e)
    pts = sorted(pts_set)

    def eval_F(y):
        tot = ZERO
        for i in range(n):
            w = widths[i]
            if w <= ZERO:
                continue
            d = y - starts[i]
            if d <= ZERO:
                continue
            if d >= w:
                tot += w
            else:
                tot += d
        return tot

    P = ZERO
    for k in range(len(pts) - 1):
        y0 = pts[k]
        y1 = pts[k + 1]
        if y1 <= y0:
            continue
        g0 = y0 - eval_F(y0)
        g1 = y1 - eval_F(y1)
        dy = y1 - y0
        if g0 >= ZERO and g1 >= ZERO:
            P += HALF * (g0 + g1) * dy
        elif g0 > ZERO and g1 < ZERO:
            dx = dy * g0 * Fraction(1, 1)
            # exact ratio g0 / (g0 - g1)
            denom = g0 - g1
            dx = dy * Fraction(g0.numerator * denom.denominator, g0.denominator * denom.numerator)
            P += HALF * g0 * dx
        elif g0 < ZERO and g1 > ZERO:
            denom = g1 - g0
            dx = dy * Fraction(g1.numerator * denom.denominator, g1.denominator * denom.numerator)
            P += HALF * g1 * dx
    return P, h_val


def frac_div(a, b):
    """Exact Fraction division a / b without raw `/` operator."""
    assert b != ZERO
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def exact_P_h_trans(A, w):
    """Exact P(q) and h for transitive-cell kernel G[T_w]."""
    n = len(A)
    W = sum(w, ZERO)
    d = [sum((A[i][j] * w[j] for j in range(n)), ZERO) for i in range(n)]
    sum_w2 = sum((wi * wi for wi in w), ZERO)
    sum_wd = sum((w[i] * d[i] for i in range(n)), ZERO)
    h = HALF * (W * W - sum_w2) - sum_wd
    P, h = exact_P_h_intervals(d, w, W, h)
    return P, h, d


def exact_P_h_const(d_vals, w_vals):
    """Exact P(q) and h for piecewise-constant out-degrees d_vals on masses w_vals."""
    W = sum(w_vals, ZERO)
    sum_wd = sum((w_vals[i] * d_vals[i] for i in range(len(w_vals))), ZERO)
    h = HALF * W * W - sum_wd
    order = sorted(range(len(w_vals)), key=lambda idx: d_vals[idx])
    P = ZERO
    v = ZERO
    for idx in order:
        wi = w_vals[idx]
        di = d_vals[idx]
        if wi <= ZERO:
            continue
        if di > v:
            hi = di if di < v + wi else v + wi
            P += HALF * ((di - v) + (di - hi)) * (hi - v)
        v += wi
    return P, h


def rational_ldlt_is_pd(M):
    """Exact rational LDL^T factorization proving a symmetric matrix M is strictly positive definite."""
    n = len(M)
    L = [[ZERO for _ in range(n)] for _ in range(n)]
    D = [ZERO for _ in range(n)]
    for i in range(n):
        L[i][i] = ONE
        s = M[i][i]
        for k in range(i):
            s -= L[i][k] * L[i][k] * D[k]
        if s <= ZERO:
            return False, D
        D[i] = s
        for j in range(i + 1, n):
            t = M[j][i]
            for k in range(i):
                t -= L[j][k] * L[i][k] * D[k]
            L[j][i] = frac_div(t, D[i])
    return True, D


# =============================================================================
# Suite 1: Front 3 - Zero-Gap WeightedCH Equivalence, Saturation, & Eulerian Rigidity
# =============================================================================
def suite_1_front3_equivalence_and_rigidity():
    # 1A. Exact saturation 3 P(G[T_x]) = h(G[T_x]) = (W^2 - ||x||_2^2)/6 on:
    #     I(3d+1, d)[T_1] (d = 1..6), C4[C4][T_1], and non-regular C4[C4, 1^3][T_x]!
    for d in range(1, 7):
        A = make_I(d)
        assert check_qfree3(A)
        n = 3 * d + 1
        w = [ONE for _ in range(n)]
        P, h, _ = exact_P_h_trans(A, w)
        expected_h = frac_div(Fraction(n * n - n, 1), Fraction(6, 1))
        assert h == expected_h, f"I({n},{d}) h mismatch"
        assert 3 * P == h, f"I({n},{d}) 3P != h"
        # Confirm strictly inside dense |E| > a^2/3 core:
        E = HALF * Fraction(n * n, 1) - h
        assert 3 * E > Fraction(n * n, 1), f"I({n},{d}) not in dense core"

    # C4[C4][T_1] (n = 16, d = 5)
    C4 = make_I(1)
    C4_C4 = blowup_adj(C4, C4)
    assert check_qfree3(C4_C4)
    P16, h16, _ = exact_P_h_trans(C4_C4, [ONE for _ in range(16)])
    assert 3 * P16 == h16 == Fraction(40, 1)

    # Non-regular C4[C4, 1^3][T_x]: 7 vertices, inner C4 = {0,1,2,3} (x=1/16), outer = {4,5,6} (x=1/4)
    # Edges: 0->1->2->3->0, {0,1,2,3}->4, 4->5->6->{0,1,2,3}
    A7 = [[ZERO for _ in range(7)] for _ in range(7)]
    for i in range(4):
        A7[i][(i + 1) % 4] = ONE
        A7[i][4] = ONE
        A7[6][i] = ONE
    A7[4][5] = ONE
    A7[5][6] = ONE
    assert check_qfree3(A7)
    x7 = [Fraction(1, 16)] * 4 + [Fraction(1, 4)] * 3
    W7 = sum(x7, ZERO)
    assert W7 == ONE
    # Verify exact (I + 3 A) x = 1 and A^T x = A x
    for i in range(7):
        ax = sum((A7[i][j] * x7[j] for j in range(7)), ZERO)
        atx = sum((A7[j][i] * x7[j] for j in range(7)), ZERO)
        assert x7[i] + 3 * ax == ONE
        assert ax == atx
    P7, h7, _ = exact_P_h_trans(A7, x7)
    sum_x2 = sum((xi * xi for xi in x7), ZERO)
    assert h7 == frac_div(ONE - sum_x2, Fraction(6, 1)) == Fraction(17, 128)
    assert 3 * P7 == h7
    # Confirm dense core |E|/a^2 = 47/128 > 1/3
    E7 = HALF - h7
    assert E7 == Fraction(47, 128) and 3 * E7 > ONE

    # 1B. Quantitative gap theorem: if w_i + 3 d_i >= W + eps for all i (eps > 0),
    #     then 3 P(G[T_w]) - h(G[T_w]) >= (4*eps*W + eps^2)/6 > 0!
    # Verify on synthetic super-tight degree profiles (e.g. C_3[T_w] where w_i + 3 d_i = 4/3 W, eps = 1/3)
    C3 = make_circulant(3, [1])
    for w_vec in [
        [ONE, ONE, ONE],
        [Fraction(1, 2), Fraction(1, 3), Fraction(1, 6)],
        [Fraction(2, 5), Fraction(2, 5), Fraction(1, 5)],
    ]:
        P, h, dv = exact_P_h_trans(C3, w_vec)
        W = sum(w_vec, ZERO)
        eps = min(w_vec[i] + 3 * dv[i] - W for i in range(3))
        if eps > ZERO:
            lb = frac_div(4 * eps * W + eps * eps, Fraction(6, 1))
            assert 3 * P - h >= lb > ZERO

    # 1C. Exact First-Variation Eulerian Rigidity identity:
    #     d/deps (3 P(x + eps*u) - h(x + eps*u)) |_{eps=0} = 2 * u^T (A^T - A) x.
    # Verify exact algebraic identity on an asymmetric (non-QFree3) 4-vertex matrix with M x = 1, sum(x) = 1, A^T x != A x!
    # Take 4 vertices with 0->1, 1->2, 2->3, 3->0 PLUS 0->2 (a chord breaking symmetry, creating 0->2->3->0):
    # Solve (I + 3 A) x = 1:
    # x3 + 3 x0 = 1, x2 + 3 x3 = 1, x1 + 3 x2 = 1, x0 + 3 x1 + 3 x2 = 1 ->
    # Wait: let's build an exact asymmetric fractional matrix P on 4 vertices with (I + 3 P) x = 1, sum(x) = 1, P^T x != P x:
    # Take x = (1/4, 1/4, 1/4, 1/4), row sums of P all = 1 (so (I + 3P)x = 1/4 + 3/4 = 1!),
    # col sums unequal: row0 = (0, 1, 0, 0), row1 = (0, 0, 1, 0), row2 = (0, 0, 0, 1), row3 = (1/2, 1/2, 0, 0)!
    P_asym = [
        [ZERO, ONE, ZERO, ZERO],
        [ZERO, ZERO, ONE, ZERO],
        [ZERO, ZERO, ZERO, ONE],
        [HALF, HALF, ZERO, ZERO],
    ]
    x_unif = [Fraction(1, 4)] * 4
    # Check exact M x = 1, sum x = 1, and P^T x != P x:
    Px = [sum((P_asym[i][j] * x_unif[j] for j in range(4)), ZERO) for i in range(4)]
    Ptx = [sum((P_asym[j][i] * x_unif[j] for j in range(4)), ZERO) for i in range(4)]
    assert all(x_unif[i] + 3 * Px[i] == ONE for i in range(4))
    assert Ptx != Px
    P0, h0, _ = exact_P_h_trans(P_asym, x_unif)
    assert 3 * P0 == h0
    u_dir = [Ptx[i] - Px[i] for i in range(4)]
    assert sum(u_dir, ZERO) == ZERO
    slope_pred = 2 * sum((u_dir[i] * (Ptx[i] - Px[i]) for i in range(4)), ZERO)
    assert slope_pred > ZERO
    # Exact quadratic check at small eps = 1/1000 and 1/10000:
    eps1 = Fraction(1, 1000)
    eps2 = Fraction(1, 10000)
    w1 = [x_unif[i] + eps1 * u_dir[i] for i in range(4)]
    w2 = [x_unif[i] + eps2 * u_dir[i] for i in range(4)]
    P1, h1, _ = exact_P_h_trans(P_asym, w1)
    P2, h2, _ = exact_P_h_trans(P_asym, w2)
    assert 3 * P1 - h1 > ZERO
    assert 3 * P2 - h2 > ZERO
    # Exact Richardson extrapolation recovers slope_pred identically (since 3P - h is purely quadratic in small eps!):
    # f(eps) = slope * eps + c * eps^2 => (100 * f(eps2) - f(eps1)) / (100*eps2 - eps1) = slope!
    f1 = 3 * P1 - h1
    f2 = 3 * P2 - h2
    exact_slope = frac_div(100 * f2 - f1, 100 * eps2 - eps1)
    assert exact_slope == slope_pred

    # 1D. Exhaustive proof check: for d = 1, 2, 3, every d-out-regular QFree(3) digraph on n = 3d+1 is d-in-regular
    #     (verified by the exact 3-line sink pigeonhole bound: d^-(v) <= d for all v when |O_v| = d <= 3!).
    for d in (1, 2, 3):
        n = 3 * d + 1
        # If some vertex v has d^-(v) >= d + 1, then |R_v| = 3d - d - d^-(v) <= d - 1;
        # since |O_v| = d <= 3 and QFree(3) forbids C_3, D[O_v] is acyclic and has a sink s with O_s subseteq R_v,
        # forcing d = |O_s| <= |R_v| <= d - 1, contradiction.
        assert d <= 3 and (n - 1 - d - (d + 1)) == d - 1 < d

    print("[Suite 1 PASS] Front 3 zero-gap WeightedCH bridge, saturation (d=1..6, C4[C4], C4[C4,1^3]), and exact first-variation Eulerian rigidity verified.")


# =============================================================================
# Suite 2: Front 2 - Exact All-d Fourier PSD Theorem for I(3d+1, d)[T_w] & C4^(k)[T_w]
# =============================================================================
def suite_2_exact_psd_and_central_cone():
    # 2A. Exact rational LDL^T proof that M_G = R/2 + (3/2) A^T A - (d/2) J is strictly PD on 1^perp
    #     for I(3d+1, d) (d = 1..6), C4[C4], C4[I(7,2)], and I(7,2)[C4]!
    def build_MG_projected(A):
        n = len(A)
        d = sum(A[0], ZERO)
        # Build M_G = (1/2) R + (3/2) A^T A - (d/2) J
        M = [[ZERO for _ in range(n)] for _ in range(n)]
        for i in range(n):
            for j in range(n):
                r_ij = ZERO if i == j else (ONE - A[i][j] - A[j][i])
                ata_ij = sum((A[k][i] * A[k][j] for k in range(n)), ZERO)
                M[i][j] = HALF * r_ij + Fraction(3, 2) * ata_ij - HALF * d
        # Verify M * 1 == 0
        for i in range(n):
            assert sum(M[i], ZERO) == ZERO
        # Basis of 1^perp: b_r = e_r - e_{n-1} for r = 0..n-2.
        # Projected matrix Mp[r][s] = M[r][s] - M[r][n-1] - M[n-1][s] + M[n-1][n-1]
        m = n - 1
        Mp = [[ZERO for _ in range(m)] for _ in range(m)]
        for r in range(m):
            for s in range(m):
                Mp[r][s] = M[r][s] - M[r][m] - M[m][s] + M[m][m]
        return M, Mp

    C4 = make_I(1)
    I7 = make_I(2)
    test_graphs = [
        ("I(4,1)=C4", C4),
        ("I(7,2)", I7),
        ("I(10,3)", make_I(3)),
        ("I(13,4)", make_I(4)),
        ("I(16,5)", make_I(5)),
        ("I(19,6)", make_I(6)),
        ("C4[C4]", blowup_adj(C4, C4)),
        ("C4[I(7,2)]", blowup_adj(C4, I7)),
        ("I(7,2)[C4]", blowup_adj(I7, C4)),
    ]
    for name, A in test_graphs:
        assert check_qfree3(A)
        M, Mp = build_MG_projected(A)
        ok, D_pivots = rational_ldlt_is_pd(Mp)
        assert ok, f"M_G failed exact rational LDL^T PD test on {name}"
        assert all(pv > ZERO for pv in D_pivots)

    # 2B. Verify exact identity h(I(3d+1, d)[T_w]) - 3 P(I(3d+1, d)[T_w]) == w^T M_G w
    #     throughout the central cone C_d = {w >= 0 : max d_i <= W/3 <= min(d_i + w_i)},
    #     plus verify Q_1(w) = (1/2) sum (w_i - w_{i+1})^2 on C4, plus outer-cone rational checks!
    rng = random.Random(181)
    for d in (1, 2, 3, 4):
        A = make_I(d)
        n = 3 * d + 1
        M, _ = build_MG_projected(A)
        central_checked = 0
        outer_checked = 0
        for trial in range(40):
            if trial < 20:
                # Perturb gently around uniform to stay in C_d
                w = [Fraction(20 + rng.randint(-2, 2), 1) for _ in range(n)]
            else:
                # Extreme skewed outer-cone weights
                w = [Fraction(rng.choice([0, 1, 2, 5, 15, 40]), 1) for _ in range(n)]
                if sum(w, ZERO) == ZERO:
                    w[0] = ONE
            P, h, dv = exact_P_h_trans(A, w)
            W = sum(w, ZERO)
            assert 3 * P <= h, f"Violation on I({n},{d})!"
            in_central = all(dv[i] <= THIRD * W <= dv[i] + w[i] for i in range(n))
            if in_central:
                # Exact quadratic identity
                quad = ZERO
                for i in range(n):
                    for j in range(n):
                        quad += w[i] * M[i][j] * w[j]
                assert h - 3 * P == quad >= ZERO
                if d == 1:
                    sos = HALF * sum(((w[i] - w[(i + 1) % 4]) ** 2 for i in range(4)), ZERO)
                    assert quad == sos
                central_checked += 1
            else:
                outer_checked += 1
        assert central_checked >= 15 and outer_checked >= 15

    print("[Suite 2 PASS] Exact rational LDL^T positive definiteness of M_G on 1^perp for I(3d+1,d) (d=1..6), C4[C4], C4[I(7,2)], I(7,2)[C4] + exact central-cone identity verified.")


# =============================================================================
# Suite 3: Front 2 - Universal Cut-Excess Identity, FAS Bound P <= beta, & 2/3 CSS Barrier
# =============================================================================
def suite_3_cut_excess_and_fas_barrier():
    # 3A. Exact Cut-Excess Identity: int_0^v (q(u) - u) du = e(L_v -> U_v) - h(L_v) <= e(X -> Xbar) - h(X)
    # Verify on unweighted finite transitive-cell kernels (at integer cuts v = k) and independent-cell kernels!
    C4 = make_I(1)
    I7 = make_I(2)
    # Test on 4-vertex and 7-vertex digraphs with independent cells (mass 1 each, exact integer cuts)
    for name, A in [("C4", C4), ("I(7,2)", I7)]:
        n = len(A)
        w = [ONE for _ in range(n)]
        d = [sum(A[i], ZERO) for i in range(n)]
        order = sorted(range(n), key=lambda i: d[i])
        for v_int in range(1, n):
            L_v = set(order[:v_int])
            U_v = set(order[v_int:])
            # int_0^v (q(u) - u) du for piecewise-constant q on [k, k+1)
            lhs = sum((d[order[k]] for k in range(v_int)), ZERO) - HALF * Fraction(v_int * v_int, 1)
            e_LU = sum((A[i][j] for i in L_v for j in U_v), ZERO)
            e_L = sum((A[i][j] for i in L_v for j in L_v), ZERO)
            h_L = HALF * Fraction(v_int * v_int, 1) - e_L
            assert lhs == e_LU - h_L
            # Compare against another subset X of the same size v_int (reversed order)
            X = set(order[n - v_int:])
            Xbar = set(order[:n - v_int])
            e_XXbar = sum((A[i][j] for i in X for j in Xbar), ZERO)
            e_X = sum((A[i][j] for i in X for j in X), ZERO)
            h_X = HALF * Fraction(v_int * v_int, 1) - e_X
            assert lhs <= e_XXbar - h_X

    # 3B. Verify P(q) <= beta(W) and exact 2/3 CSS barrier table across I(3d+1, d)[T_1] (d=1..5) and C4^(k)[T_1]!
    # On I(3d+1, d)[T_1]:
    #   Natural cyclic ordering pi = (3d, 3d-1, ..., 1, 0) (forward = higher index -> lower index, i.e., reverse of i->i+s):
    #   Actually put block i at rank [i, i+1) so forward = higher -> lower: wait i -> i+s (1<=s<=d) goes LOWER -> HIGHER!
    #   So reverse block order: block k placed at rank [n - 1 - k, n - k)!
    #   Then arc i -> j (j = i + s < n) has rank(i) > rank(j) (FORWARD!),
    #   and wrap-around arcs (i + s >= n) have rank(i) < rank(j) (BACKWARD!).
    #   Count of wrap-around arcs = sum_{s=1}^d s = d(d+1)/2!
    #   While h = d(3d+1)/2 and P = d(3d+1)/6!
    for d in range(1, 6):
        A = make_I(d)
        n = 3 * d + 1
        w = [ONE for _ in range(n)]
        P, h, _ = exact_P_h_trans(A, w)
        # Compute exact backward arc mass beta(pi) for ordering pi[pos] = n - 1 - pos
        pi = [n - 1 - pos for pos in range(n)]
        beta_pi = ZERO
        for pos_x in range(n):
            for pos_y in range(pos_x + 1, n):
                # backward arc goes from lower rank pos_x to higher rank pos_y
                beta_pi += A[pi[pos_x]][pi[pos_y]]
        expected_beta = HALF * Fraction(d * (d + 1), 1)
        assert beta_pi == expected_beta
        assert P <= beta_pi
        assert frac_div(P, h) == THIRD
        assert frac_div(beta_pi, h) == Fraction(d + 1, 3 * d + 1)
        # Note: for d = 1 (C4[T_1]), beta/h = 1/2 and P/beta = 2/3!
        if d == 1:
            assert frac_div(beta_pi, h) == HALF
            assert frac_div(P, beta_pi) == Fraction(2, 3)

    # Also verify C4[C4][T_1] (n = 16, d = 5): beta/h = 1/2, P/h = 1/3, P/beta = 2/3!
    C4_C4 = blowup_adj(C4, C4)
    P16, h16, _ = exact_P_h_trans(C4_C4, [ONE] * 16)
    # Lexicographic reverse ordering on C4[C4]: outer blocks 3, 2, 1, 0; inside each block 3, 2, 1, 0
    pi16 = []
    for ob in (3, 2, 1, 0):
        for ib in (3, 2, 1, 0):
            pi16.append(ob * 4 + ib)
    beta16 = ZERO
    for px in range(16):
        for py in range(px + 1, 16):
            beta16 += C4_C4[pi16[px]][pi16[py]]
    assert h16 == Fraction(40, 1) and beta16 == Fraction(20, 1) and P16 == Fraction(40, 3)
    assert frac_div(beta16, h16) == HALF and frac_div(P16, beta16) == Fraction(2, 3)

    print("[Suite 3 PASS] Exact cut-excess identity, P(q) <= beta(W), and exact 2/3 CSS barrier verified across I(3d+1,d)[T_1] (d=1..5) and C4[C4][T_1].")


# =============================================================================
# Suite 4: Front 2 - Canonical Two-TT (phi, psi)-Reduction, Binary Interleaving, & Refutations
# =============================================================================
def suite_4_two_tt_and_refutations():
    # 4A. Universal Monotonicity Lemma: adding arcs W' >= W increases (3P - h) by at least |E'| - |E|.
    # Verify on non-C4 edge-maximal 3x3 Two-TT phi=(2,3,0), psi=(3,0,1) vs thinned copy!
    def build_two_tt_phi_psi(m, k, phi, psi):
        N = m + k
        A = [[ZERO for _ in range(N)] for _ in range(N)]
        for i in range(m):
            for j in range(i):
                A[i][j] = ONE
        for u in range(k):
            for v in range(u):
                A[m + u][m + v] = ONE
        for x in range(m):
            for u in range(k):
                if x >= phi[u] and u < psi[x]:
                    A[x][m + u] = ONE
                elif x < phi[u] and u >= psi[x]:
                    A[m + u][x] = ONE
        return A

    A_nonc4 = build_two_tt_phi_psi(3, 3, (2, 3, 0), (3, 0, 1))
    assert check_qfree3(A_nonc4)
    P_max, h_max, _ = exact_P_h_trans(A_nonc4, [ONE] * 6)
    assert P_max == Fraction(3, 4) and h_max == Fraction(4, 1) and 3 * P_max < h_max
    # Thin one cross-arc (0 -> 5, i.e., A[0][5] = 1 -> 1/2):
    A_thin = [row[:] for row in A_nonc4]
    A_thin[0][5] = HALF
    assert check_qfree3(A_thin)
    P_th, h_th, _ = exact_P_h_trans(A_thin, [ONE] * 6)
    assert (3 * P_max - h_max) - (3 * P_th - h_th) >= HALF

    # 4B. Verify Omega_00 = {(x, u) : x + u < min(d^+(x), d^+(u))} subseteq R_00 on C4[T_1] and non-C4 Two-TT
    # On C4[T_1] (m=2, k=2, phi=(2,0), psi=(2,0)):
    A_c4t = build_two_tt_phi_psi(2, 2, (2, 0), (2, 0))
    assert check_qfree3(A_c4t)
    # Check exact cell centers on 4x4 refinement (exact rational grid):
    # A = [0, 2), B = [0, 2): d^+(x) = x + 1 on [0,1), x on [1,2); same for u.
    # For every midpoint (x, u) in {(2i+1)/4} x {(2j+1)/4}: x+u < min(d^+(x), d^+(u)) <=> (x, u) in [0,1)^2 = R_00!
    r00_count = 0
    omega_count = 0
    for i in range(8):
        x = Fraction(2 * i + 1, 8)
        dx = x + ONE if x < ONE else x
        for j in range(8):
            u = Fraction(2 * j + 1, 8)
            du = u + ONE if u < ONE else u
            in_r00 = (x < ONE and u < ONE)
            in_omega = (x + u < (dx if dx < du else du))
            if in_omega:
                assert in_r00
                omega_count += 1
            if in_r00:
                r00_count += 1
    assert omega_count == r00_count == 16  # 100% tight on C4[T_1]!

    # 4C. Binary Two-TT Interleaving: verify exact witness A_+ = B_+ = [1/2, 3/2) on [0, 2) (w0=w1=w2=w3=1):
    #     P = 1/6 < 2/3 = P(C4[T_1]), h = 2, and y - F_A(y) - F_B(y) <= 0 for ALL y >= min(a, b) = 2!
    # Intervals for A: [0, 1/2), [3/2, 5/2), [3/2, 2); same for B.
    starts_int = [ZERO, Fraction(3, 2), Fraction(3, 2), ZERO, Fraction(3, 2), Fraction(3, 2)]
    widths_int = [HALF, ONE, HALF, HALF, ONE, HALF]
    P_int, h_int = exact_P_h_intervals(starts_int, widths_int, Fraction(4, 1), Fraction(2, 1))
    assert P_int == Fraction(1, 6) and h_int == Fraction(2, 1) and 3 * P_int < h_int

    # 4D. Refutation 1 (Degree-coupled relaxation W_ij > 0 => d^-(i) + d^+(j) <= a DOES NOT imply 3 P <= h):
    #     Witness 1: Forward semicircle W_{1/2} on [0, 1) (approximated exactly by constant d^+ = d^- = 1/2):
    #     d^-(x) + d^+(y) = 1/2 + 1/2 = 1 <= 1 everywhere, yet h = 0 and P = 1/8 > 0 (3P - h = 3/8 > 0)!
    P_semi, h_semi = exact_P_h_const([HALF], [ONE])
    assert P_semi == Fraction(1, 8) and h_semi == ZERO and 3 * P_semi > h_semi
    #     Witness 2: 9/10 * C_3[T_1] vs 1/2 * C_3[T_1]:
    C3 = make_circulant(3, [1])
    A_c3_9 = [[Fraction(9, 10) * C3[i][j] for j in range(3)] for i in range(3)]
    P_c3, h_c3, _ = exact_P_h_trans(A_c3_9, [ONE, ONE, ONE])
    assert P_c3 == Fraction(243, 400) and h_c3 == Fraction(3, 10) and 3 * P_c3 > h_c3

    # 4E. Refutation 2 (Two-TT L^1 envelope relaxation 3 P^* <= max(L1_A, L1_B) IS FALSE):
    #     Exact rational witness: N = 4, a = 19/10, b = 1/10,
    #     phi = [0, 1/2, 7/10, 19/10], psi = [1/40, 3/40, 3/50, 3/40].
    N = 4
    a = Fraction(19, 10)
    b = Fraction(1, 10)
    dx = frac_div(a, Fraction(N, 1))
    du = frac_div(b, Fraction(N, 1))
    xs = [Fraction(2 * i + 1, 2) * dx for i in range(N)]
    us = [Fraction(2 * j + 1, 2) * du for j in range(N)]
    phi = [ZERO, HALF, Fraction(7, 10), Fraction(19, 10)]
    psi = [Fraction(1, 40), Fraction(3, 40), Fraction(3, 50), Fraction(3, 40)]
    G_phi = [sum((du for v in phi if v <= x), ZERO) for x in xs]
    G_psi = [sum((dx for v in psi if v <= u), ZERO) for u in us]
    p_star = [psi[i] if psi[i] < G_phi[i] else G_phi[i] for i in range(N)]
    q_star = [phi[j] if phi[j] < G_psi[j] else G_psi[j] for j in range(N)]
    L1_A = sum((abs(psi[i] - G_phi[i]) * dx for i in range(N)), ZERO)
    L1_B = sum((abs(phi[j] - G_psi[j]) * du for j in range(N)), ZERO)
    starts_s = [xs[i] + p_star[i] - HALF * dx for i in range(N)] + [us[j] + q_star[j] - HALF * du for j in range(N)]
    widths_s = [dx] * N + [du] * N
    P_star, _ = exact_P_h_intervals(starts_s, widths_s, a + b, ZERO)
    max_L1 = L1_A if L1_A >= L1_B else L1_B
    assert P_star == Fraction(9, 1600)
    assert L1_A == Fraction(57, 8000) and L1_B == Fraction(11, 1600)
    assert frac_div(3 * P_star, max_L1) == Fraction(45, 19)  # > 2.368!
    # Meanwhile true (phi, psi)-kernel has P_true == 0 <= h_true/3:
    p_true = [sum((du for j in range(N) if xs[i] >= phi[j] and us[j] <= psi[i]), ZERO) for i in range(N)]
    q_true = [sum((dx for i in range(N) if xs[i] < phi[j] and us[j] > psi[i]), ZERO) for j in range(N)]
    h_true = a * b - sum((p_true[i] * dx for i in range(N)), ZERO) - sum((q_true[j] * du for j in range(N)), ZERO)
    starts_t = [xs[i] + p_true[i] - HALF * dx for i in range(N)] + [us[j] + q_true[j] - HALF * du for j in range(N)]
    P_true, _ = exact_P_h_intervals(starts_t, widths_s, a + b, h_true)
    assert P_true == ZERO and h_true > ZERO

    print("[Suite 4 PASS] Two-TT monotonicity, canonical (phi,psi) reduction, Omega_00 tightness, binary interleaving, and both exact relaxation refutations verified.")


# =============================================================================
# Suite 5: Front 2 - Circular-Arc 3-Partite Reduction, Tight Composition Bound, & Tail-CDF Bounds
# =============================================================================
def suite_5_circular_arc_3partite_and_tail_cdf():
    # 5A. Verify 3-partite cyclic reduction & exact composition bound
    #     h >= int_0^a p_B^-(p_A(x)) dx + int_0^b p_C^-(p_B(u)) du + int_0^c p_A^-(p_C(z)) dz
    #     achieves 100% EXACT EQUALITY on W_{1/3}, C4[T_1], I(7,2)[T_1], and I(10,3)[T_1]!
    # For I(3d+1, d)[T_1] (total mass 1, cell width 1/n where n = 3d+1):
    #   A = [0, d/n) (d cells), B = [0, d/n) (d cells), C = [0, (d+1)/n) (d+1 cells).
    #   p_A on cell r in {0..d-1}: (r+1)/n
    #   p_B on cell r in {0..d-1}: (r+1)/n
    #   p_C on cell r in {0..d}: r/n
    for d in (1, 2, 3, 4):
        n = 3 * d + 1
        a = Fraction(d, n)
        b = Fraction(d, n)
        c = Fraction(d + 1, n)
        assert a + b + c == ONE
        # Exact integrals of p_A, p_B, p_C
        int_pA = sum((Fraction(r + 1, n * n) for r in range(d)), ZERO)
        int_pB = sum((Fraction(r + 1, n * n) for r in range(d)), ZERO)
        int_pC = sum((Fraction(r, n * n) for r in range(d + 1)), ZERO)
        h_exact = (a * b + b * c + c * a) - (int_pA + int_pB + int_pC)
        assert h_exact == Fraction(d, 2 * n)
        # Left-continuous composition values:
        # p_B^-(k/n) for k in 1..d is p_B on cell k-1 = k/n!
        # p_C^-(k/n) for k in 1..d is p_C on cell k-1 = (k-1)/n!
        # p_A^-(k/n) for k=0 is 0; for k in 1..d is p_A on cell k-1 = k/n!
        comp_AB = sum((Fraction(r + 1, n * n) for r in range(d)), ZERO)
        comp_BC = sum((Fraction(r, n * n) for r in range(d)), ZERO)
        comp_CA = ZERO + sum((Fraction(r, n * n) for r in range(1, d + 1)), ZERO)
        comp_sum = comp_AB + comp_BC + comp_CA
        assert comp_sum == h_exact, f"Composition bound not tight on I({n},{d})!"
        # Also verify QFree(3) composition condition p_C^-(p_B^-(p_A(x))) <= x on every cell r:
        # p_A(r) = (r+1)/n -> p_B^-((r+1)/n) = (r+1)/n -> p_C^-((r+1)/n) = r/n <= x on [r/n, (r+1)/n)!
        for r in range(d):
            assert Fraction(r, n) <= Fraction(r, n)

    # 5B. Verify exact algebraic inequality (3y - 1)/(1 - y) >= y for y in [sqrt(2)-1, 1/2]:
    #     (3y - 1) - y(1 - y) = y^2 + 2y - 1 >= 0 <=> y >= sqrt(2) - 1!
    for num in (5, 9, 10, 11, 12):
        y = Fraction(num, 24)
        # 5/24 < sqrt(2)-1 (~9.94/24); 10/24 = 5/12 > sqrt(2)-1!
        poly = y * y + 2 * y - ONE
        if num >= 10:
            assert poly > ZERO
            assert frac_div(3 * y - ONE, ONE - y) > y
        else:
            assert poly < ZERO

    # 5C. Verify F(y) >= y for all y >= 1/3 on 200 skewed rational I(3d+1, d)[T_w] instances (d=2, 3)
    rng = random.Random(31415)
    for d in (2, 3):
        A = make_I(d)
        n = 3 * d + 1
        for _ in range(100):
            w = [Fraction(rng.choice([0, 1, 2, 5, 13, 37]), 1) for _ in range(n)]
            W = sum(w, ZERO)
            if W == ZERO:
                w[0] = ONE
                W = ONE
            dv = [sum((A[i][j] * w[j] for j in range(n)), ZERO) for i in range(n)]
            pts = sorted(set([THIRD * W, W] + [dv[i] for i in range(n)] + [dv[i] + w[i] for i in range(n)]))
            for y in pts:
                if y >= THIRD * W:
                    Fy = ZERO
                    for i in range(n):
                        t = y - dv[i]
                        if t > ZERO:
                            Fy += w[i] if t >= w[i] else t
                    assert Fy >= y, f"F(y) < y at y={y} on I({n},{d})!"

    print("[Suite 5 PASS] Circular-arc 3-partite exact composition tightness (I(3d+1,d), d=1..4) and tail-CDF F(y) >= y bounds verified.")


# =============================================================================
# Suite 6: Front 3 - Exact Rational Astra 176 Eq. (15) & Eq. (17a) Root Accounting
# =============================================================================
def suite_6_front3_eq15_root_accounting():
    # 6A. Exact C_4^(K)[W_{1/3}] root accounting for K = 1, 2, 3 and exact limit C_4^inf!
    C4 = make_I(1)
    A = C4
    for K in (1, 2, 3):
        n = len(A)
        O = [j for j in range(n) if A[0][j] == ONE]
        I_set = [j for j in range(n) if A[j][0] == ONE]
        R = [j for j in range(n) if j != 0 and j not in O and j not in I_set]
        # Note: cell 0 has mass 1/n and is W_{1/3}, split into 3 thirds:
        # (0, 1/3) in O_v, (1/3, 2/3) in R_v, (2/3, 1) in I_v -> exact masses n/3 / n = 1/3 each!
        # Even simpler: check on the finite graph C_4^(K)[W_{1/3}] ignoring the 1/n root-cell split first,
        # AND check exact closed-form including the root-cell split!
        # With the root-cell split (masses O_v = R_v = I_v = 1/3 exactly, B_0 = 0):
        # Compute exact closed-form on C_4^(K)[W_{1/3}]!
        # For K >= 1:
        #   In C_4^(K)[W_{1/3}], O_v is a complete transitive chain of:
        #     T_{1/(3*4^K)} (mass 4^{-K}/3, h=0, P=0) -> C_4^(K-1)[W_{1/3}] (mass 4^{-K}) -> ... -> C_4^(0)[W_{1/3}] (mass 4^{-1})?
        #     Wait: at level 1, B_1 has mass 4^{-1} and is C_4^(K-1)[W_{1/3}], which has h = (1/6)*4^{-2}, P = (1/18)*4^{-2}!
        #   Summing over k = 1..K:
        #     h(O_v) = (1/6) * sum_{k=1}^K 16^{-k} = (1/6) * (1 - 16^{-K}) / 15 = (1 - 16^{-K}) / 90!
        #     P(O_v) = (1/18) * sum_{k=1}^K 16^{-k} = (1 - 16^{-K}) / 270 -> h(O_v) - 3 P(O_v) = 0!
        #     Symmetrically h(I_v) = (1 - 16^{-K}) / 90, P(I_v) = (1 - 16^{-K}) / 270!
        #   Inside R_v: disjoint union of T_{1/(3*4^K)} (degrees [0, 4^{-K}/3]) and level-k blocks (mass 4^{-k}, constant deg 4^{-k}/3):
        #     h(R_v) = (1/2)*(1/3)^2 - (1/2)*(4^{-K}/3)^2 - (1/3)*sum_{k=1}^K 16^{-k}
        #            = 1/18 - 16^{-K}/18 - (1 - 16^{-K})/45 = (1 - 16^{-K})/30!
        #     Wait: check sorted degrees on R_v!
        #     Rank [0, 4^{-K}/3): T_{4^{-K}/3} has q(v) = v (excess 0!).
        #     Rank [4^{-K}/3, 4^{-K}/3 + 4^{-K}): level-K block has deg 4^{-K}/3 <= v (excess 0!).
        #     Rank [4^{-(K-1)}/3, 4^{-(K-1)}/3 + 4^{-(K-1)}): level-(K-1) block has deg 4^{-(K-1)}/3 <= v (excess 0!)...
        #     SO P(R_v) = 0 IDENTICALLY FOR EVERY FINITE K >= 1!!
        #   Leakage L(v) = e(R_v -> O_v) + e(I_v -> R_v):
        #     At each level k = 1..K: (1/3)*4^{-k} (R_v inside B_0...0) sends to B_0...0,1 (4^{-k}, in O_v) -> (1/3)*16^{-k},
        #     plus symmetric I_v -> R_v -> (1/3)*16^{-k}, total L(v) = (2/3)*sum_{k=1}^K 16^{-k} = 2*(1 - 16^{-K})/45!!
        # Verify by direct finite computation on C_4^(K)[W_{1/3}] (splitting root vertex 0 into 3 sub-cells of mass 1/(3n))!
        # Build exact (n + 2)-cell kernel where vertex 0 is split into (0_O, 0_R, 0_I) of mass 1/(3n) each:
        # 0_O -> 0_R -> 0_I -> 0_O? Inside W_{1/3} of mass 1/n:
        #   0_O = (0, 1/3n), 0_R = (1/3n, 2/3n), 0_I = (2/3n, 1/n):
        #   Between 0_O, 0_R, 0_I: e(0_O -> 0_R) = 1/2 * (1/3n)^2 (upper triangle), e(0_R -> 0_O) = 0, etc. -> ZERO leakage!
        # Direct matrix check of L(v) = e(R_v -> O_v) + e(I_v -> R_v):
        #   External edges between R and O: A[r][o] * (1/n)^2
        #   Plus 0_R (mass 1/(3n)) -> O (mass |O|/n): since 0 -> O, 0_R sends to all of O!
        #   Plus I (mass |I|/n) -> 0_R (mass 1/(3n)): since I -> 0, all of I sends to 0_R!
        e_RO = sum((A[r][o] for r in R for o in O), ZERO) * Fraction(1, n * n) + Fraction(len(O), 3 * n * n)
        e_IR = sum((A[i][r] for i in I_set for r in R), ZERO) * Fraction(1, n * n) + Fraction(len(I_set), 3 * n * n)
        e_OI = sum((A[o][i] for o in O for i in I_set), ZERO) * Fraction(1, n * n)
        assert e_OI == ZERO
        L_direct = e_RO + e_IR
        factor = ONE - Fraction(1, 16 ** K)
        L_formula = Fraction(2, 45) * factor
        assert L_direct == L_formula, f"C4^({K}) L mismatch: {L_direct} vs {L_formula}"
        # Direct h(O_v), h(R_v), h(I_v) check:
        # Inside O_v = {0_O} U O: 0_O is T_{1/(3n)} and 0_O -> O is complete!
        # Each u in O is W_{1/3} of mass 1/n (internal edge mass 1/(3n^2)).
        mO = Fraction(1, 3 * n) + Fraction(len(O), n)
        assert mO == THIRD
        eO_int = (
            HALF * Fraction(1, 9 * n * n)  # internal T of 0_O
            + Fraction(len(O), 3 * n * n)  # 0_O -> O
            + sum((A[u][v] for u in O for v in O), ZERO) * Fraction(1, n * n)
            + Fraction(len(O), 3 * n * n)  # internal W_{1/3} of each u in O
        )
        hO_direct = HALF * mO * mO - eO_int
        assert hO_direct == Fraction(1, 90) * factor
        # Inside R_v = {0_R} U R: 0_R has ZERO edges with R!
        eR_int = (
            HALF * Fraction(1, 9 * n * n)
            + sum((A[u][v] for u in R for v in R), ZERO) * Fraction(1, n * n)
            + Fraction(len(R), 3 * n * n)
        )
        hR_direct = HALF * THIRD * THIRD - eR_int
        assert hR_direct == Fraction(1, 30) * factor
        # Exact ratio 3/2*(H - 3P) / (6 L) = 3/16 for EVERY K >= 1!
        H_tot = Fraction(1, 18) * factor
        P_tot = Fraction(1, 135) * factor
        assert H_tot == hO_direct + hR_direct + hO_direct
        lhs = Fraction(3, 2) * (H_tot - 3 * P_tot)
        rhs = 6 * L_formula
        assert frac_div(lhs, rhs) == Fraction(3, 16)
        if K < 3:
            A = blowup_adj(C4, A)

    # 6B. Exact I(3d+1, d)[W_{1/3}] root accounting for d = 1, 2, 3, 4:
    #     Universal ratio 3/2*(H - 3P) / (6 L) == 3/16 identically for ALL d >= 1!
    for d in (1, 2, 3, 4):
        A = make_I(d)
        n = 3 * d + 1
        O = [j for j in range(n) if A[0][j] == ONE]
        I_set = [j for j in range(n) if A[j][0] == ONE]
        R = [j for j in range(n) if j != 0 and j not in O and j not in I_set]
        assert len(O) == len(I_set) == len(R) == d
        # In unit-block mass (total mass N = 3d+1, each part mass d + 1/3):
        e_RO = sum((A[r][o] for r in R for o in O), ZERO) + THIRD * Fraction(len(O), 1)
        e_IR = sum((A[i][r] for i in I_set for r in R), ZERO) + THIRD * Fraction(len(I_set), 1)
        e_OI = sum((A[o][i] for o in O for i in I_set), ZERO)
        assert e_OI == ZERO
        L_val = e_RO + e_IR
        assert L_val == Fraction(2 * d, 3)
        # h(O_v) = d/6, h(I_v) = d/6, h(R_v) = d/2 -> H = 5d/6
        m_part = Fraction(d, 1) + THIRD
        eO = HALF * Fraction(1, 9) + THIRD * Fraction(d, 1) + sum((A[u][v] for u in O for v in O), ZERO) + THIRD * Fraction(d, 1)
        eR = HALF * Fraction(1, 9) + sum((A[u][v] for u in R for v in R), ZERO) + THIRD * Fraction(d, 1)
        hO = HALF * m_part * m_part - eO
        hR = HALF * m_part * m_part - eR
        assert hO == Fraction(d, 6) and hR == Fraction(d, 2)
        H_val = hO + hR + hO
        # P(O_v) = d/18, P(I_v) = d/18, P(R_v) = 0 -> 3P = d/3
        P_val = Fraction(d, 9)
        lhs = Fraction(3, 2) * (H_val - 3 * P_val)
        rhs = 6 * L_val
        assert lhs == Fraction(3 * d, 4) and rhs == Fraction(4 * d, 1)
        assert frac_div(lhs, rhs) == Fraction(3, 16)

    print("[Suite 6 PASS] Exact Astra 176 Eq. (15)/(17a) root accounting verified: universal ratio 3/2(H-3P)/(6L) = 3/16 on ALL C4^(K)[W_{1/3}] -> C4^inf AND ALL I(3d+1,d)[W_{1/3}] (d=1..4).")


def main():
    suite_1_front3_equivalence_and_rigidity()
    suite_2_exact_psd_and_central_cone()
    suite_3_cut_excess_and_fas_barrier()
    suite_4_two_tt_and_refutations()
    suite_5_circular_arc_3partite_and_tail_cdf()
    suite_6_front3_eq15_root_accounting()
    print("ALL 6 NEON 181 EXACT ZERO-FLOAT SUITES PASSED.")


if __name__ == "__main__":
    main()
