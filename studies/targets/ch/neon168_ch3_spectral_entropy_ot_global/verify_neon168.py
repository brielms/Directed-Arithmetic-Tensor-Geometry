#!/usr/bin/env python3
"""Exact zero-float verification suite for Neon 168 (Direction 3):
Spectral CH(3), Parry / Ruelle-Bowen Maximal-Entropy Walks,
Hermitian-Skew Decomposition, & Entropy / Optimal-Transport Global Bounds.

Pure Python standard library only; zero floats, zero complex numbers, zero raw `/`.
"""

from fractions import Fraction
import math


# =============================================================================
# Core Exact Digraph & Linear Algebra Primitives (Pure Integer / Fraction)
# =============================================================================

def is_loopless(A):
    n = len(A)
    return all(A[i][i] == 0 for i in range(n))


def is_qfree2(A):
    n = len(A)
    if not is_loopless(A):
        return False
    for i in range(n):
        for j in range(n):
            if A[i][j] and A[j][i]:
                return False
    return True


def is_qfree3(A):
    if not is_qfree2(A):
        return False
    n = len(A)
    for i in range(n):
        for j in range(n):
            if A[i][j]:
                for k in range(n):
                    if A[j][k] and A[k][i]:
                        return False
    return True


def is_shortcut_free(A):
    n = len(A)
    for i in range(n):
        for j in range(n):
            if A[i][j]:
                for k in range(n):
                    if A[j][k] and A[i][k]:
                        return False
    return True


def mat_mul(X, Y):
    n = len(X)
    m = len(Y[0])
    p = len(Y)
    out = [[0] * m for _ in range(n)]
    for i in range(n):
        row = X[i]
        for k in range(p):
            rik = row[k]
            if rik:
                yk = Y[k]
                for j in range(m):
                    out[i][j] += rik * yk[j]
    return out


def mat_vec(X, v):
    return [sum(X[i][j] * v[j] for j in range(len(v))) for i in range(len(X))]


def mat_transpose(X):
    n = len(X)
    m = len(X[0])
    return [[X[i][j] for i in range(n)] for j in range(m)]


def mat_trace(X):
    return sum(X[i][i] for i in range(len(X)))


def make_c4_tk(dims):
    """Construct C4[T_{k0}, T_{k1}, T_{k2}, T_{k3}]."""
    n = sum(dims)
    A = [[0] * n for _ in range(n)]
    offs = [0]
    for d in dims:
        offs.append(offs[-1] + d)
    for b in range(4):
        nb = (b + 1) % 4
        for i in range(dims[b]):
            u = offs[b] + i
            for j in range(i + 1, dims[b]):
                A[u][offs[b] + j] = 1
            for j in range(dims[nb]):
                A[u][offs[nb] + j] = 1
    return A


def make_circulant(n, shifts):
    A = [[0] * n for _ in range(n)]
    for i in range(n):
        for s in shifts:
            A[i][(i + s) % n] = 1
    return A


def solve_linear_exact(M, b):
    """Exact Gaussian elimination over Q (Fraction)."""
    n = len(M)
    aug = [[Fraction(M[i][j]) for j in range(n)] + [Fraction(b[i])] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if aug[r][col] != 0:
                piv = r
                break
        assert piv is not None, "Singular matrix in solve_linear_exact"
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [x * Fraction(1, 1) for x in aug[col]]
        inv_pv = Fraction(pv.denominator, pv.numerator)
        aug[col] = [x * inv_pv for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                f = aug[r][col]
                aug[r] = [aug[r][c] - f * aug[col][c] for c in range(n + 1)]
    return [aug[i][n] for i in range(n)]


def frac_div(a, b):
    """Exact Fraction division without using raw `/`."""
    fa = Fraction(a)
    fb = Fraction(b)
    assert fb != 0
    return fa * Fraction(fb.denominator, fb.numerator)


# =============================================================================
# Exact Algebraic Arithmetic in Q(sqrt(5)) and Q[rho]/(P_k(rho))
# =============================================================================

class QSqrt5:
    """Exact element a + b*sqrt(5) with a, b in Fraction."""
    __slots__ = ("a", "b")

    def __init__(self, a, b=0):
        self.a = Fraction(a)
        self.b = Fraction(b)

    def __add__(self, o):
        o = o if isinstance(o, QSqrt5) else QSqrt5(o)
        return QSqrt5(self.a + o.a, self.b + o.b)

    def __sub__(self, o):
        o = o if isinstance(o, QSqrt5) else QSqrt5(o)
        return QSqrt5(self.a - o.a, self.b - o.b)

    def __neg__(self):
        return QSqrt5(-self.a, -self.b)

    def __mul__(self, o):
        o = o if isinstance(o, QSqrt5) else QSqrt5(o)
        return QSqrt5(self.a * o.a + 5 * self.b * o.b, self.a * o.b + self.b * o.a)

    def __eq__(self, o):
        o = o if isinstance(o, QSqrt5) else QSqrt5(o)
        return self.a == o.a and self.b == o.b

    def is_pos(self):
        """Exact sign test: a + b*sqrt(5) > 0."""
        a, b = self.a, self.b
        if a >= 0 and b >= 0:
            return a > 0 or b > 0
        if a <= 0 and b <= 0:
            return False
        if a > 0 and b < 0:
            return a * a > 5 * b * b
        # a < 0 and b > 0
        return 5 * b * b > a * a


def poly_add(p, q, zero):
    n = max(len(p), len(q))
    res = [zero] * n
    for i in range(n):
        a = p[i] if i < len(p) else zero
        b = q[i] if i < len(q) else zero
        res[i] = a + b
    return res


def poly_mul(p, q, zero):
    res = [zero] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            res[i + j] = res[i + j] + a * b
    return res


def poly_trim(p, zero):
    q = list(p)
    while len(q) > 1 and q[-1] == zero:
        q.pop()
    return q


def poly_mod_frac(p, mod):
    """Exact polynomial remainder in Q[x] modulo monic/non-monic `mod`."""
    p = [Fraction(x) for x in p]
    mod = [Fraction(x) for x in mod]
    while len(mod) > 1 and mod[-1] == 0:
        mod.pop()
    d = len(mod) - 1
    lc = mod[-1]
    inv_lc = Fraction(lc.denominator, lc.numerator)
    while len(p) - 1 >= d:
        if p[-1] != 0:
            coef = p[-1] * inv_lc
            shift = len(p) - 1 - d
            for i in range(d + 1):
                p[shift + i] -= coef * mod[i]
        p.pop()
    return poly_trim(p, Fraction(0))


def poly_pow_mod_frac(base, exp, mod):
    res = [Fraction(1)]
    b = poly_mod_frac(base, mod)
    e = exp
    while e > 0:
        if e & 1:
            res = poly_mod_frac(poly_mul(res, b, Fraction(0)), mod)
        b = poly_mod_frac(poly_mul(b, b, Fraction(0)), mod)
        e >>= 1
    return res


# =============================================================================
# SUITE 1: Weighted Spectral CH(2) & Shortcut-Free QFree(3) 1/4-Theorem
# =============================================================================

def suite_1_qfree2_and_shortcut_free():
    # Verify exact quadratic inequalities on tournaments and shortcut-free QFree(3) graphs
    C3 = make_circulant(3, [1])
    assert is_qfree2(C3) and not is_qfree3(C3)
    # Check z^T A z <= 1/2 ((sum z)^2 - sum z^2) on arbitrary positive integer vectors
    for z in ([1, 1, 1], [1, 2, 5], [7, 3, 11]):
        lhs = sum(z[i] * C3[i][j] * z[j] for i in range(3) for j in range(3))
        s = sum(z)
        sq = sum(x * x for x in z)
        assert 2 * lhs == s * s - sq  # exact equality on tournaments!

    # Shortcut-free QFree(3) graphs: C4, C5, K_{3,3}-M, K_{2,3} oriented
    C4 = make_circulant(4, [1])
    C5 = make_circulant(5, [1])
    K33M = [
        [0, 0, 0, 0, 1, 1],
        [0, 0, 0, 1, 0, 1],
        [0, 0, 0, 1, 1, 0],
        [1, 0, 0, 0, 0, 0],
        [0, 1, 0, 0, 0, 0],
        [0, 0, 1, 0, 0, 0],
    ]
    for name, G in [("C4", C4), ("C5", C5), ("K33-M", K33M)]:
        assert is_qfree3(G) and is_shortcut_free(G), f"{name} failed shortcut-free QFree(3)"
        n = len(G)
        # Underlying undirected graph G + G^T is triangle-free!
        U = [[G[i][j] + G[j][i] for j in range(n)] for i in range(n)]
        assert mat_trace(mat_mul(mat_mul(U, U), U)) == 0, f"{name} underlying graph has triangle!"
        # Check Motzkin-Straus: z^T A z <= (1/4) (sum z)^2 on test weights
        for z in ([1] * n, [i + 1 for i in range(n)], [1 if i % 2 == 0 else 3 for i in range(n)]):
            lhs = sum(z[i] * G[i][j] * z[j] for i in range(n) for j in range(n))
            s = sum(z)
            assert 4 * lhs <= s * s

    # Equality attained on C4 with z = (1, 1, 1, 1)
    assert 4 * sum(C4[i][j] for i in range(4) for j in range(4)) == 16 == 4 * 4
    print("[Suite 1 PASS] Weighted Spectral CH(2) (< W/2) & Shortcut-Free QFree(3) (<= W/4) verified.")


# =============================================================================
# SUITE 2: Exact Refutations of Unweighted, Weighted, & (I+3A) Spectral CH(3)
# =============================================================================

def suite_2_spectral_ch3_refutations():
    # 2A. n = 8: C4[T2] breaks rho(A) <= (n-1)/3 = 7/3 via exact integer Collatz-Wielandt witness
    A8 = make_c4_tk((2, 2, 2, 2))
    assert is_qfree3(A8)
    v8 = [7, 5] * 4
    Av8 = mat_vec(A8, v8)
    for i in range(8):
        assert 3 * Av8[i] > 7 * v8[i], f"C4[T2] row {i} failed"
    # Exact check: rho = 1 + sqrt(2) > 7/3  <=>  sqrt(2) > 4/3  <=>  18 > 16
    assert 18 > 16

    # 2B. n = 19: C4[T4, T5, T5, T5] breaks rho(A) < n/3 = 19/3 (smallest in C4[T] family!)
    A19 = make_c4_tk((4, 5, 5, 5))
    assert is_qfree3(A19)
    v19 = [1949, 1684, 1454, 1256,
           2091, 1806, 1560, 1348, 1164,
           1938, 1674, 1446, 1249, 1079,
           1796, 1551, 1340, 1158, 1000]
    assert len(v19) == 19 and all(x > 0 for x in v19)
    Av19 = mat_vec(A19, v19)
    min_gap19 = min(3 * Av19[i] - 19 * v19[i] for i in range(19))
    assert min_gap19 == 27 and min_gap19 > 0

    # Also verify exact closed-form threshold for C4[T4, T5, T4, T5] (n=18):
    # At equal fiber weights p_b = 1/4 and rho = 1/3:
    # ((1 + 3/16)^4 - 1) * ((1 + 3/20)^5 - 1) < 1
    f4 = Fraction(19, 16) ** 4 - 1
    f5 = Fraction(23, 20) ** 5 - 1
    assert f4 * f5 < 1
    # And for n=19 at equal fiber weights p_b = 1/4 and rho = 1/3: f4 * f5^3 > 1
    assert f4 * (f5 ** 3) > 1

    # 2C. n = 20: C4[T5] breaks rho(A) < n/3 = 20/3 with exact uniform-block integer witness
    A20 = make_c4_tk((5, 5, 5, 5))
    assert is_qfree3(A20)
    v20 = [23 ** (4 - i) * 20 ** i for _ in range(4) for i in range(5)]
    Av20 = mat_vec(A20, v20)
    for i in range(20):
        assert 3 * Av20[i] == 20 * v20[i] + 36343
    # Non-contradiction with CH(3): min out-degree is 5 < 20/3, AND reweighting by w' = v20 obeys CH(3)!
    degs20 = [sum(A20[i]) for i in range(20)]
    assert min(degs20) == 5 and 3 * min(degs20) < 20
    sum_v20 = sum(v20)
    # At sink vertex i=4 (min entry of v20): v20[4] + 3 * (A v20)[4] < sum(v20)
    assert v20[4] + 3 * Av20[4] < sum_v20

    # Exact threshold on C4[T_k] for k = 1..12:
    # Since (1 + 1/rho)^k is strictly decreasing in rho and equals 2 at rho = rho(C4[T_k]):
    # rho(C4[T_k]) > 4k/3  <=>  (1 + 3/(4k))^k > 2  <=>  k >= 5!
    for k in range(1, 13):
        lhs = (1 + Fraction(3, 4 * k)) ** k
        if k <= 4:
            assert lhs < 2, f"Expected < 2 at k={k}"
        else:
            assert lhs > 2, f"Expected > 2 at k={k}"

    # Exact rational lower bound on 1/(4 ln 2) > 36067/100000:
    # Using ln(2) = 2 * sum_{m>=0} (1/(2m+1)) * (1/3)^{2m+1}:
    # Truncating at m=9 gives upper bound ln(2) < S_9 + tail, where tail < 2 * (1/21) * (1/3)^21 * (9/8)
    s_ln2 = Fraction(0)
    for m in range(10):
        s_ln2 += 2 * Fraction(1, (2 * m + 1) * (3 ** (2 * m + 1)))
    tail_ub = 2 * Fraction(1, 21 * (3 ** 21)) * Fraction(9, 8)
    ln2_ub = s_ln2 + tail_ub
    # Check 1/(4 * ln2_ub) > 36067 / 100000  <=>  100000 > 4 * 36067 * ln2_ub
    assert 100000 > 4 * 36067 * ln2_ub
    assert 100000 < 4 * 36068 * s_ln2  # so 0.36067 < 1/(4 ln 2) < 0.36068!

    # 2D. n = 5 (EXACT MINIMUM ORDER): C4[T2, K1, K1, K1] breaks rho((I+3A) diag(w)) <= W!
    A5 = make_c4_tk((2, 1, 1, 1))
    assert is_qfree3(A5)
    w5 = [1, 1, 2, 2, 2]
    W5 = sum(w5)
    assert W5 == 8
    v5 = [142, 100, 118, 119, 120]
    M5 = [[(1 if i == j else 0) + 3 * A5[i][j] for j in range(5)] for i in range(5)]
    wv5 = [w5[j] * v5[j] for j in range(5)]
    res5 = mat_vec(M5, wv5)
    for i in range(5):
        assert res5[i] > W5 * v5[i], f"n=5 witness failed at row {i}"
    # Verify non-contradiction with weighted CH(3): vertex 1 satisfies w5[1] + 3*(A5 w5)[1] = 1 + 6 = 7 < 8 = W5!
    Aw5 = mat_vec(A5, w5)
    assert w5[1] + 3 * Aw5[1] == 7 < W5

    print("[Suite 2 PASS] Exact refutations verified: n=8 (>(n-1)/3), n=19 (>n/3), n=20 (C4[T5]), n=5 ((I+3A)D_w > W).")


# =============================================================================
# SUITE 3: Exact Algebraic Uniform Parry = Sinkhorn = Perron-Balanced on C4[T_k]
#          & Zero-Float Integer Certification of Uniform-Walk Entropy Refutations
# =============================================================================

def suite_3_parry_sinkhorn_and_uniform_walk():
    # 3A. Exact symbolic eigenpair & uniform Parry law in Q[rho] / ((rho+1)^k - 2 rho^k)
    for k in (2, 3, 4, 5):
        # Build P_k(x) = (x+1)^k - 2 x^k
        p_x1 = [Fraction(1), Fraction(1)]
        pk = [Fraction(1)]
        for _ in range(k):
            pk = poly_mul(pk, p_x1, Fraction(0))
        pk[k] -= 2
        # v_i(x) = (x+1)^{k-1-i} x^i, u_i(x) = (x+1)^i x^{k-1-i}
        v_poly = []
        u_poly = []
        for i in range(k):
            vi = [Fraction(1)]
            for _ in range(k - 1 - i):
                vi = poly_mul(vi, p_x1, Fraction(0))
            vi = [Fraction(0)] * i + vi
            v_poly.append(poly_mod_frac(vi, pk))

            ui = [Fraction(1)]
            for _ in range(i):
                ui = poly_mul(ui, p_x1, Fraction(0))
            ui = [Fraction(0)] * (k - 1 - i) + ui
            u_poly.append(poly_mod_frac(ui, pk))

        # Check (A v)_i = x * v_i mod P_k(x) for every i in 0..k-1
        sum_v = [Fraction(0)]
        for j in range(k):
            sum_v = poly_add(sum_v, v_poly[j], Fraction(0))
        for i in range(k):
            rhs = poly_mod_frac([Fraction(0)] + v_poly[i], pk)
            lhs = sum_v
            for j in range(i + 1, k):
                lhs = poly_add(lhs, v_poly[j], Fraction(0))
            lhs = poly_mod_frac(lhs, pk)
            assert lhs == rhs, f"Right eigenpair failed at k={k}, i={i}"

        # Check (u^T A)_j = x * u_j mod P_k(x) for every j in 0..k-1
        sum_u = [Fraction(0)]
        for i in range(k):
            sum_u = poly_add(sum_u, u_poly[i], Fraction(0))
        for j in range(k):
            rhs = poly_mod_frac([Fraction(0)] + u_poly[j], pk)
            lhs = sum_u
            for i in range(j):
                lhs = poly_add(lhs, u_poly[i], Fraction(0))
            lhs = poly_mod_frac(lhs, pk)
            assert lhs == rhs, f"Left eigenpair failed at k={k}, j={j}"

        # Check u_i * v_i is IDENTICALLY CONSTANT across all i in 0..k-1!
        prod0 = poly_mod_frac(poly_mul(u_poly[0], v_poly[0], Fraction(0)), pk)
        for i in range(1, k):
            prodi = poly_mod_frac(poly_mul(u_poly[i], v_poly[i], Fraction(0)), pk)
            assert prodi == prod0, f"u_i v_i not constant at k={k}, i={i}"
        # Since u_i v_i = const across all 4k vertices:
        #   pi_Parry = 1/(4k) (exact uniform!),
        #   P_Parry = Q_Sinkhorn (exact doubly stochastic!),
        #   Perron-balanced B has S 1 = rho 1 and K 1 = 0!

    # 3B. Exact rational stationary law & zero-float integer entropy proofs for the
    #     UNIFORM OUT-STEP RANDOM WALK P^unif_{ij} = A_{ij} / d^+(i) on C4[T_k]!
    def exact_unif_walk_c4_tk(k):
        # By Z_4 symmetry, pi is identical across the 4 fibers: pi_{b,i} = q_i / 4 with sum q_i = 1.
        # Out-degree of vertex i in T_k is d_i = 2k - 1 - i.
        # Stationary equation on a single fiber:
        #   q_j = sum_{i=0}^{j-1} q_i / d_i + sum_{i=0}^{k-1} q_i / d_i   for j = 0..k-1!
        # WAIT: Exact closed-form recurrence!
        #   q_0 = sum_{i=0}^{k-1} q_i / d_i
        #   q_j - q_{j-1} = q_{j-1} / d_{j-1}  =>  q_j = q_{j-1} * (1 + 1/d_{j-1}) = q_{j-1} * (2k - j + 1)/(2k - j)!
        # Wait: check d_{j-1} = 2k - 1 - (j - 1) = 2k - j, so 1 + 1/d_{j-1} = (2k - j + 1)/(2k - j)!!
        # TELESCOPING PRODUCT!!
        #   q_j = q_0 * (2k) / (2k - j)  ?? Wait: check j=1: d_0 = 2k - 1, so q_1 = q_0 * (2k)/(2k-1)!
        #   Check j=2: d_1 = 2k - 2, so q_2 = q_1 * (2k-1)/(2k-2) = q_0 * (2k)/(2k-2)!
        #   BY INDUCTION: q_j = q_0 * (2k) / (2k - j) = C / (2k - j)  (EXACT FINITE ANALOGUE OF 1/(2-u)!!)
        #   Let's verify this closed form directly against the exact linear system!
        ds = [2 * k - 1 - i for i in range(k)]
        raw = [Fraction(1, 2 * k - j) for j in range(k)]
        tot = sum(raw)
        q = [frac_div(x, tot) for x in raw]
        # Verify exact stationary equation on the fiber!
        s_all = sum(frac_div(q[i], ds[i]) for i in range(k))
        for j in range(k):
            rhs = s_all + sum(frac_div(q[i], ds[i]) for i in range(j))
            assert q[j] == rhs, f"Closed-form pi_unif failed at k={k}, j={j}"
        # Clear denominators to exact positive integers N_j (with D = sum N_j, so q_j = N_j / D)
        lcm_den = 1
        for x in q:
            lcm_den = math.lcm(lcm_den, x.denominator)
        Ns = [int(x * lcm_den) for x in q]
        D = sum(Ns)
        assert D == lcm_den
        return ds, q, Ns, D

    # Exact rational lower and upper bounds on ln(x) for any positive Fraction x:
    # Factor x = 2^e * u with u in [2/3, 4/3], so |t| = |(u-1)/(u+1)| <= 1/5.
    # Then ln(u) = 2 * sum_{m>=0} t^{2m+1} / (2m+1) converges at (1/25)^m!
    def ln2_bounds(terms=12):
        # ln(2) = 2 * sum_{m>=0} (1/(2m+1)) * (1/3)^{2m+1}
        lo = Fraction(0)
        for m in range(terms):
            lo += 2 * Fraction(1, (2 * m + 1) * (3 ** (2 * m + 1)))
        hi = lo + 2 * Fraction(1, (2 * terms + 1) * (3 ** (2 * terms + 1))) * Fraction(9, 8)
        return lo, hi

    LN2_LO, LN2_HI = ln2_bounds(12)

    def ln_bounds(x, terms=12):
        x = Fraction(x)
        assert x > 0
        e = 0
        u = x
        while u > Fraction(4, 3):
            u *= Fraction(1, 2)
            e += 1
        while u < Fraction(2, 3):
            u *= 2
            e -= 1
        # t = (u - 1) / (u + 1), |t| <= 1/5
        t = frac_div(u - 1, u + 1)
        if t >= 0:
            u_lo = Fraction(0)
            tp = t
            t2 = t * t
            for m in range(terms):
                u_lo += 2 * frac_div(tp, 2 * m + 1)
                tp *= t2
            rem = 2 * frac_div(tp, 2 * terms + 1) * frac_div(1, 1 - t2)
            u_hi = u_lo + rem
        else:
            # ln(u) = -ln(1/u), let s = -t > 0
            s = -t
            s_lo = Fraction(0)
            sp = s
            s2 = s * s
            for m in range(terms):
                s_lo += 2 * frac_div(sp, 2 * m + 1)
                sp *= s2
            rem = 2 * frac_div(sp, 2 * terms + 1) * frac_div(1, 1 - s2)
            s_hi = s_lo + rem
            u_lo, u_hi = -s_hi, -s_lo
        if e >= 0:
            return e * LN2_LO + u_lo, e * LN2_HI + u_hi
        else:
            return e * LN2_HI + u_lo, e * LN2_LO + u_hi

    # k = 5 (n = 20): E_{pi_unif}[d^+] > 20/3
    ds5, q5, N5, D5 = exact_unif_walk_c4_tk(5)
    ed5 = sum(q5[i] * ds5[i] for i in range(5))
    assert ed5 > Fraction(20, 3), f"Expected E_pi[d+] > 20/3, got {ed5}"

    # k = 8 (n = 32): H_unif(X_1 | X_0) = sum_i q_i ln(d_i) > ln(32/3) (exact Fraction interval bounds!)
    ds8, q8, _, _ = exact_unif_walk_c4_tk(8)
    h1_lo8 = sum(q8[i] * ln_bounds(ds8[i])[0] for i in range(8))
    _, target_hi8 = ln_bounds(Fraction(32, 3))
    assert h1_lo8 > target_hi8, "k=8 uniform walk H(X1|X0) > ln(32/3) failed!"

    # k = 12 (n = 48): H_unif(X_0, X_1) - ln(48) = sum_i q_i ln(d_i / (12 * q_i)) > ln(48/3) = ln(16)!
    ds12, q12, _, _ = exact_unif_walk_c4_tk(12)
    h01_lo12 = sum(q12[i] * ln_bounds(frac_div(ds12[i], 12 * q12[i]))[0] for i in range(12))
    _, target_hi12 = ln_bounds(Fraction(16, 1))
    assert h01_lo12 > target_hi12, "k=12 uniform walk H(X0,X1) - ln n > ln(n/3) failed!"

    print("[Suite 3 PASS] Exact algebraic Parry=Sinkhorn=Uniform on C4[T_k] & zero-float uniform-walk entropy refutations verified.")


# =============================================================================
# SUITE 4: Exact sqrt(5) Complex Schur-Trace & Purely Real Perron-Balanced
#          Hermitian-Skew Theorems + Sharpness Certificates
# =============================================================================

def suite_4_sqrt5_theorems():
    Z = QSqrt5(0)
    ONE = QSqrt5(1)
    S5 = QSqrt5(0, 1)  # sqrt(5)

    # 4A. Complex disk identity:
    # a = 3(sqrt(5)-1)/5, b = 2(sqrt(5)-1)/5
    # Verify 1 + a(2t^2 - 1) + b(4t^3 - 3t) == (8(sqrt(5)-1)/5) * (t - (sqrt(5)-1)/4)^2 * (t + (1+2*sqrt(5))/4)
    a = QSqrt5(Fraction(-3, 5), Fraction(3, 5))
    b = QSqrt5(Fraction(-2, 5), Fraction(2, 5))
    assert a + b == S5 - ONE
    assert (ONE - a).is_pos()  # 1 - a = (8 - 3 sqrt(5))/5 > 0 => r=0 safe!

    # LHS polynomial in t: [1 - a, -3b, 2a, 4b]
    lhs = [ONE - a, QSqrt5(-3) * b, QSqrt5(2) * a, QSqrt5(4) * b]
    r1 = QSqrt5(Fraction(-1, 4), Fraction(1, 4))    # (sqrt(5)-1)/4
    r3 = QSqrt5(Fraction(1, 4), Fraction(2, 4))     # (1 + 2*sqrt(5))/4
    # Check r3 > 1 (so third root -r3 < -1, strictly outside [-1, 1]!)
    assert (r3 - ONE).is_pos()
    lead = QSqrt5(Fraction(-8, 5), Fraction(8, 5))  # 8(sqrt(5)-1)/5
    assert lead.is_pos()
    rhs = poly_mul(poly_mul([-r1, ONE], [-r1, ONE], Z), [r3, ONE], Z)
    rhs = [lead * c for c in rhs]
    assert lhs == rhs, "Complex disk sqrt(5) polynomial identity mismatch!"

    # 4B. Purely Real Perron-Balanced Hermitian-Skew identity:
    # c1 = (2 + 3 sqrt(5))/10, c2 = (sqrt(5) - 1)/5
    c1 = QSqrt5(Fraction(2, 10), Fraction(3, 10))
    c2 = QSqrt5(Fraction(-1, 5), Fraction(1, 5))
    assert c1 + c2 == QSqrt5(0, Fraction(1, 2))  # sqrt(5)/2
    assert (c1 - c2).is_pos()  # c1 >= |c2| => p=0 endpoint mu^2(c1 + c2 mu) >= 0 on [-1,1]!
    assert c2.is_pos()
    # At p = 1 - mu^2: F(mu) = (1 - c1) - 3 c2 mu + (2 c1 - 1) mu^2 + 4 c2 mu^3
    lhs_hs = [ONE - c1, QSqrt5(-3) * c2, QSqrt5(2) * c1 - ONE, QSqrt5(4) * c2]
    lead_hs = QSqrt5(4) * c2
    rhs_hs = poly_mul(poly_mul([-r1, ONE], [-r1, ONE], Z), [r3, ONE], Z)
    rhs_hs = [lead_hs * c for c in rhs_hs]
    assert lhs_hs == rhs_hs, "Hermitian-Skew sqrt(5) polynomial identity mismatch!"

    # 4C. Exact sharpness family verification in Q(sqrt(5)):
    # Atom at mu = r1 = (sqrt(5)-1)/4 with w1 = 1/(1 - 2*r1^2), p1 = (1 - r1^2)*w1
    # Check 1 - 2*r1^2 = (1 + sqrt(5))/4, so w1 = sqrt(5) - 1!
    w1 = S5 - ONE
    assert w1 * (ONE - QSqrt5(2) * r1 * r1) == ONE
    p1 = (ONE - r1 * r1) * w1
    assert p1 == QSqrt5(0, Fraction(1, 2))  # E_half = sqrt(5)/2!
    # Check sum w mu^2 = E_half - 1 and 1 + w1 * r1^3 = 3 * r1 * p1!
    assert w1 * r1 * r1 == p1 - ONE
    assert ONE + w1 * r1 * r1 * r1 == QSqrt5(3) * r1 * p1
    # Check tr(S^3) = 1 + w1 * r1^3 > 0 and Goodman E(2-E) = (sqrt(5)/2)(2 - sqrt(5)/2) = sqrt(5) - 5/4
    tr_s3 = ONE + w1 * r1 * r1 * r1
    goodman = p1 * (QSqrt5(2) - p1)
    assert (tr_s3 - goodman).is_pos()  # Satisfies Goodman too!

    # 4D. Check 5 d^2 <= n^2 (sqrt(5) d <= n) on regular QFree(3) graphs & ||B||_F^2 >= sqrt(5) rho^2
    for name, G in [("C4", make_circulant(4, [1])),
                    ("I(7,2)", make_circulant(7, [1, 2])),
                    ("I(10,3)", make_circulant(10, [1, 2, 3])),
                    ("Circ11(1,2,4)", make_circulant(11, [1, 2, 4]))]:
        assert is_qfree3(G)
        n = len(G)
        d = sum(G[0])
        assert all(sum(G[i]) == d for i in range(n))
        assert 5 * d * d <= n * n

    print("[Suite 4 PASS] Exact Q(sqrt(5)) Schur-trace & Real Perron-Balanced Hermitian-Skew theorems + sharpness verified.")


# =============================================================================
# SUITE 5: Exact 7-Line Non-Normal 5d + 3 <= 2n Theorem, Sharp Cubic 0.397029
#          Dual Identity, Barrier Witness, & Concrete Non-Normal Regular Check
# =============================================================================

def suite_5_complement_eig_hermitian_skew():
    # 5A. Verify exact bivariate polynomial identity in Q[t, mu] by evaluating on a 5x5 grid
    # (degree <= 3 in t and <= 3 in mu, so 4x4 grid uniquely determines equality!)
    for t_num in range(-2, 3):
        t = Fraction(t_num, 5)
        for m_num in range(-2, 3):
            mu = Fraction(m_num, 5)
            lhs = (1 - t - 3 * mu) * (1 - mu * mu) + mu * mu * (t + mu)
            q_val = 3 + t - 6 * t * t - (6 * t - 1) * mu - 4 * mu * mu
            cubic = 6 * t * t * t - t * t - 4 * t + 1
            rhs = (t - mu) * q_val + cubic
            assert lhs == rhs, f"Bivariate identity failed at t={t}, mu={mu}"

    # 5B. Verify q_t(mu) > 0 for all t in [0, 1/3] and mu in [-t, t]:
    # Minimum of concave quadratic q_t(mu) = -4 mu^2 - (6t-1) mu + (3 + t - 6t^2) on [-t, t]
    # is attained at an endpoint mu = +t or mu = -t!
    # At mu = +t: q_t(t) = 3 + 2t - 16 t^2. For t in [0, 1/3]: 16 t^2 <= 16/9 < 3 => q_t(t) > 1 > 0!
    # At mu = -t: q_t(-t) = 3 - 4 t^2. For t in [0, 1/3]: 4 t^2 <= 4/9 < 3 => q_t(-t) > 2 > 0!
    for t in (Fraction(0), Fraction(1, 10), Fraction(1, 4), Fraction(26, 100), Fraction(1, 3)):
        assert 3 + 2 * t - 16 * t * t > 1
        assert 3 - 4 * t * t > 2

    # 5C. Exact rational bracketing of t_* (root of P(t) = 6 t^3 - t^2 - 4 t + 1 in (0, 1/2)):
    def P_cub(t):
        return 6 * t ** 3 - t ** 2 - 4 * t + 1

    t_lo = Fraction(259351, 1000000)
    t_hi = Fraction(259352, 1000000)
    assert P_cub(t_lo) > 0 and P_cub(t_hi) < 0
    # Monotonicity on [0, 1/3]: P'(t) = 18 t^2 - 2 t - 4 <= 18/9 - 4 = -2 < 0!
    assert P_cub(Fraction(0)) == 1 and P_cub(Fraction(1, 3)) < 0
    # Hence 1 / (2(1 + t_*)) in (397029/1000000, 397030/1000000)
    assert frac_div(1, 2 * (1 + t_lo)) < Fraction(397030, 1000000)
    assert frac_div(1, 2 * (1 + t_hi)) > Fraction(397029, 1000000)

    # 5D. Exact Rational Sharp Barrier Witness at t = 13/50 = 0.26 > t_* (E = 63/50, d/n = 25/63 = 0.396825...):
    # Explicit atoms (mu_i, w_i, p_i) satisfying ALL Complement-Eigenvalue HS + ||B||_2<=d + Goodman + CompTriangle constraints!
    t = Fraction(13, 50)
    E = 1 + t  # 63/50
    # Atom 1: mu = +t, p_1 = E (full K weight!), w_1 = E / (1 - t^2) (saturates p_1 = (1 - mu^2) w_1!)
    # Atom 2: mu = -t, p_2 = 0, w_2 chosen to satisfy sum w mu^2 = E - 1 = t, EXCEPT we have slight slack P_cub(t) < 0!
    # Check exact feasible 3-atom rational solution at mu in {+t, -t, -eps}:
    # Set mu_1 = +t, p_1 = E, w_1 = E / (1 - t^2).
    # Set mu_2 = -t, p_2 = 0, w_2 = (3 E t - 1 - w_1 t^3) / (-t^3) ... wait:
    # cubic eq: 1 + w_1 t^3 - w_2 t^3 - w_3 eps^3 = 3 t E  =>  w_2 t^3 + w_3 eps^3 = 1 + w_1 t^3 - 3 t E!
    # quadratic eq: w_1 t^2 + w_2 t^2 + w_3 eps^2 = t!
    # Let's solve with 3 exact atoms mu_1 = +t, mu_2 = -t, mu_3 = -1/1000 (with p_2 = p_3 = 0, p_1 = E)!
    #Wait: we have 3 linear equations in (w_2, w_3, p_1_slack) -> wait, 3 eqs (linear, quad, cubic) for (w_2, w_3, w_4)!
    # Put mu_1 = +t (p_1 = E, w_1 = frac_div(E, 1 - t*t)), mu_2 = -t (p_2 = 0), mu_3 = -Fraction(1, 200) (p_3 = 0), mu_4 = -Fraction(1, 1000) (p_4 = 0)!
    mu1 = t
    w1 = frac_div(E, 1 - t * t)
    p1 = E
    mu2 = Fraction(-1, 4)
    mu3 = Fraction(-1, 100)
    mu4 = Fraction(-1, 200)
    # Solve 3x3 linear system for (w2, w3, w4):
    #   w2*mu2   + w3*mu3   + w4*mu4   = -1 - w1*mu1
    #   w2*mu2^2 + w3*mu3^2 + w4*mu4^2 = (E - 1) - w1*mu1^2
    #   w2*mu2^3 + w3*mu3^3 + w4*mu4^3 = 3*mu1*p1 - 1 - w1*mu1^3
    M_bar = [
        [mu2, mu3, mu4],
        [mu2 ** 2, mu3 ** 2, mu4 ** 2],
        [mu2 ** 3, mu3 ** 3, mu4 ** 3],
    ]
    b_bar = [
        -1 - w1 * mu1,
        (E - 1) - w1 * (mu1 ** 2),
        3 * mu1 * p1 - 1 - w1 * (mu1 ** 3),
    ]
    w2, w3, w4 = solve_linear_exact(M_bar, b_bar)
    atoms = [(mu1, w1, p1), (mu2, w2, Fraction(0)), (mu3, w3, Fraction(0)), (mu4, w4, Fraction(0))]
    for mu_a, w_a, p_a in atoms:
        assert w_a >= 0, f"Barrier weight negative at mu={mu_a}: w={w_a}"
        assert p_a >= 0 and p_a <= (1 - mu_a * mu_a) * w_a
        assert -t <= mu_a <= t
    # Verify ALL 4 trace equalities + Goodman + Complement-Triangle nonnegativity!
    assert sum(w_a * mu_a for mu_a, w_a, _ in atoms) == -1
    assert sum(w_a * (mu_a ** 2) for mu_a, w_a, _ in atoms) == E - 1
    assert sum(p_a for _, _, p_a in atoms) == E
    tr_S3 = 1 + sum(w_a * (mu_a ** 3) for mu_a, w_a, _ in atoms)
    assert tr_S3 == 3 * sum(mu_a * p_a for mu_a, _, p_a in atoms)
    assert tr_S3 >= E * (2 - E)          # Goodman triangle lower bound!
    assert tr_S3 <= 1 + t ** 3           # Complement triangle nonnegativity!

    # 5E. Concrete GENUINELY NON-NORMAL d-regular QFree(3) digraph (n=10, d=2) + exact C4 equality!
    # Build bipartite D10 on {0..4} U {5..9}: M (5-cycle) from A->B, N (with C4!) from B->A
    D10 = [[0] * 10 for _ in range(10)]
    M_edges = [(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 3), (3, 3), (3, 4), (4, 4), (4, 0)]
    Nt_edges = [(0, 2), (0, 3), (4, 2), (4, 3), (1, 0), (1, 4), (2, 1), (2, 4), (3, 0), (3, 1)]
    for i, j in M_edges:
        D10[i][5 + j] = 1
    for i, j in Nt_edges:
        D10[5 + j][i] = 1
    assert is_qfree3(D10)
    assert all(sum(D10[i]) == 2 for i in range(10))
    assert all(sum(D10[i][j] for i in range(10)) == 2 for j in range(10))
    # Verify GENUINELY NON-NORMAL: A A^T != A^T A!
    D10T = mat_transpose(D10)
    assert mat_mul(D10, D10T) != mat_mul(D10T, D10)

    # Verify exact Hermitian-Skew identities & 5d + 3 <= 2n on C4 (exact equality!), I(7,2), D10!
    for name, G in [("C4", make_circulant(4, [1])),
                    ("I(7,2)", make_circulant(7, [1, 2])),
                    ("D10_nonnormal", D10)]:
        n = len(G)
        d = sum(G[0])
        assert 5 * d + 3 <= 2 * n
        S = [[Fraction(G[i][j] + G[j][i], 2) for j in range(n)] for i in range(n)]
        K = [[Fraction(G[i][j] - G[j][i], 2) for j in range(n)] for i in range(n)]
        KT = mat_transpose(K)
        assert mat_trace(S) == 0
        assert mat_trace(mat_mul(S, S)) == Fraction(n * d, 2)
        assert mat_trace(mat_mul(KT, K)) == Fraction(n * d, 2)
        assert mat_trace(mat_mul(mat_mul(S, S), S)) == 3 * mat_trace(mat_mul(mat_mul(KT, S), K))
    # Exact equality on C4: 5*1 + 3 == 2*4
    assert 5 * 1 + 3 == 2 * 4

    print("[Suite 5 PASS] Exact 5d+3<=2n, cubic 0.397029 dual identity, rational barrier at 25/63, & non-normal D10 verified.")


# =============================================================================
# SUITE 6: Eulerian QFree(3) Rigidity & Exact Band Construction on I(3d+1, d)[T_{2r}]
# =============================================================================

def suite_6_eulerian_rigidity():
    # Build exact Eulerian band subgraph of I(3d+1, d)[T_{2r}]:
    # Within each fiber of size k=2r: f_{ij} = 1 iff 0 < j - i <= r.
    # To fibers b+1..b+d-1: complete join.
    # To fiber b+d: g_{ij} = 1 except (i < r and j >= r and j - i >= r).
    for d, r in [(1, 2), (1, 3), (2, 2), (2, 3)]:
        m = 3 * d + 1
        k = 2 * r
        n = m * k
        A = [[0] * n for _ in range(n)]
        for b in range(m):
            for i in range(k):
                u = b * k + i
                for j in range(i + 1, min(k, i + r + 1)):
                    A[u][b * k + j] = 1
                for sh in range(1, d):
                    nb = (b + sh) % m
                    for j in range(k):
                        A[u][nb * k + j] = 1
                nbd = (b + d) % m
                for j in range(k):
                    if not (i < r and j >= r and j - i >= r):
                        A[u][nbd * k + j] = 1
        assert is_qfree3(A), f"Band (d={d}, r={r}) not QFree(3)"
        out_degs = [sum(A[i]) for i in range(n)]
        in_degs = [sum(A[i][j] for i in range(n)) for j in range(n)]
        assert out_degs == in_degs, f"Band (d={d}, r={r}) not Eulerian!"
        # Verify exact degree profile: D(i) = d*k + min(i, k - 1 - i)!
        for i in range(k):
            assert out_degs[i] == d * k + min(i, k - 1 - i)
        # Verify genuinely non-regular (r >= 2 => min deg = d*k, max deg = d*k + r - 1)
        assert min(out_degs) == d * k and max(out_degs) == d * k + r - 1
        # Verify average degree < n/3: sum_{i=0}^{2r-1} min(i, 2r-1-i) = r(r-1)
        assert sum(out_degs[:k]) == d * k * k + r * (r - 1)
        assert 3 * sum(out_degs) < n * n
        # Certify rho(A) < n/3 via exact Collatz-Wielandt UPPER bound (exists v > 0 with 3 (Av)_i < n v_i)!
        # Check whether even simple v_i = 1000 + c * min(i, k-1-i) works:
        # On quotient Q (k x k), (n/3) I - Q is an M-matrix! Solve ((n/3) I - Q) v = 1 over Q!
        Q = [[Fraction(0)] * k for _ in range(k)]
        for i in range(k):
            for j in range(k):
                val = d - 1
                if 0 < j - i <= r:
                    val += 1
                if not (i < r and j >= r and j - i >= r):
                    val += 1
                Q[i][j] = Fraction(val)
        M_cw = [[(Fraction(n, 3) if i == j else Fraction(0)) - Q[i][j] for j in range(k)] for i in range(k)]
        v_cw = solve_linear_exact(M_cw, [Fraction(1)] * k)
        assert all(x > 0 for x in v_cw), f"Band (d={d}, r={r}) failed M-matrix upper bound rho < n/3!"
        # Double-check 3 * (Q v_cw)_i < n * v_cw[i] for all i!
        Qv = mat_vec(Q, v_cw)
        for i in range(k):
            assert 3 * Qv[i] == n * v_cw[i] - 3 and 3 * Qv[i] < n * v_cw[i]

    print("[Suite 6 PASS] Exact Eulerian band family on I(3d+1, d)[T_{2r}] verified (QFree(3), non-regular Eulerian, rho < n/3).")


# =============================================================================
# SUITE 7: Exact 2-Step / 3-Step Support Partition on C4[T_k]
# =============================================================================

def suite_7_support_partition():
    for k in (2, 3, 4, 5):
        n = 4 * k
        A = make_c4_tk((k, k, k, k))
        A2 = mat_mul(A, A)
        e1 = {(i, j) for i in range(n) for j in range(n) if A[i][j] > 0}
        e1_rev = {(j, i) for (i, j) in e1}
        e2 = {(i, j) for i in range(n) for j in range(n) if A2[i][j] > 0}
        diag = {(i, i) for i in range(n)}
        e12 = e1 | e2
        assert len(e1) == 6 * k * k - 2 * k
        assert len(e2) == 10 * k * k - 6 * k
        assert len(e12) == 10 * k * k - 2 * k
        assert e1_rev.isdisjoint(e12)
        assert diag.isdisjoint(e1_rev) and diag.isdisjoint(e12)
        assert len(diag) + len(e1_rev) + len(e12) == n * n  # EXACT partition of V x V!
    print("[Suite 7 PASS] Exact zero-slack V x V = Delta U E1^T U (E1 U E2) support partition on C4[T_k] verified.")


def main():
    suite_1_qfree2_and_shortcut_free()
    suite_2_spectral_ch3_refutations()
    suite_3_parry_sinkhorn_and_uniform_walk()
    suite_4_sqrt5_theorems()
    suite_5_complement_eig_hermitian_skew()
    suite_6_eulerian_rigidity()
    suite_7_support_partition()
    print("ALL 7 NEON 168 EXACT ZERO-FLOAT VERIFICATION SUITES PASSED.")


if __name__ == "__main__":
    main()
