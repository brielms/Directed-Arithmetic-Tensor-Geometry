#!/usr/bin/env python3
"""Neon 171 (Avenue 3): Exact Zero-Float Verification of the Continuous Resolvent Homotopy Flow.

Zero floats, zero complex literals, zero raw `/` division operators, stdlib-only.
Audited by:
  python -u -B -W error tools/audit_zero_float.py studies/targets/ch/neon171_ch3_resolvent_homotopy_flow/verify_neon171.py
"""

from fractions import Fraction
import sys


# ---------------------------------------------------------------------------
# Pure-Fraction exact arithmetic & linear algebra helpers (ZERO raw `/`)
# ---------------------------------------------------------------------------

F0 = Fraction(0, 1)
F1 = Fraction(1, 1)
F2 = Fraction(2, 1)
F3 = Fraction(3, 1)
F4 = Fraction(4, 1)


def fdiv(a, b):
    fa = a if isinstance(a, Fraction) else Fraction(a, 1)
    fb = b if isinstance(b, Fraction) else Fraction(b, 1)
    if fb == 0:
        raise ZeroDivisionError("Exact Fraction division by zero")
    return fa * Fraction(fb.denominator, fb.numerator)


def mat_zero(n, m=None):
    if m is None:
        m = n
    return [[F0 for _ in range(m)] for _ in range(n)]


def mat_eye(n):
    return [[F1 if i == j else F0 for j in range(n)] for i in range(n)]


def mat_transpose(A):
    n = len(A)
    m = len(A[0])
    return [[A[i][j] for i in range(n)] for j in range(m)]


def mat_mul(A, B):
    n = len(A)
    k = len(B)
    m = len(B[0])
    C = mat_zero(n, m)
    for i in range(n):
        rowA = A[i]
        rowC = C[i]
        for r in range(k):
            air = rowA[r]
            if air != 0:
                rowB = B[r]
                for j in range(m):
                    if rowB[j] != 0:
                        rowC[j] += air * rowB[j]
    return C


def mat_vec(A, v):
    return [sum((A[i][j] * v[j] for j in range(len(v))), F0) for i in range(len(A))]


def dot(u, v):
    return sum((u[i] * v[i] for i in range(len(u))), F0)


def mat_add(A, B, sA=F1, sB=F1):
    n = len(A)
    m = len(A[0])
    return [[sA * A[i][j] + sB * B[i][j] for j in range(m)] for i in range(n)]


def mat_scale(A, s):
    return [[s * x for x in row] for row in A]


def mat_det(A):
    n = len(A)
    M = [list(row) for row in A]
    det = F1
    for col in range(n):
        piv = None
        for r in range(col, n):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            return F0
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
            det = -det
        pv = M[col][col]
        det *= pv
        for r in range(col + 1, n):
            if M[r][col] != 0:
                fac = fdiv(M[r][col], pv)
                for c in range(col, n):
                    M[r][c] -= fac * M[col][c]
    return det


def mat_solve(A, b):
    n = len(A)
    M = [list(A[i]) + [b[i]] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            raise ZeroDivisionError("Singular matrix in mat_solve")
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        for c in range(col, n + 1):
            M[col][c] = fdiv(M[col][c], pv)
        for r in range(n):
            if r != col and M[r][col] != 0:
                fac = M[r][col]
                for c in range(col, n + 1):
                    M[r][c] -= fac * M[col][c]
    return [M[i][n] for i in range(n)]


def mat_inv(A):
    n = len(A)
    M = [list(A[i]) + [F1 if i == j else F0 for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            raise ZeroDivisionError("Singular matrix in mat_inv")
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        for c in range(col, 2 * n):
            M[col][c] = fdiv(M[col][c], pv)
        for r in range(n):
            if r != col and M[r][col] != 0:
                fac = M[r][col]
                for c in range(col, 2 * n):
                    M[r][c] -= fac * M[col][c]
    return [row[n:] for row in M]


def mat_M(A, t):
    n = len(A)
    return [[(F1 if i == j else F0) + t * A[i][j] for j in range(n)] for i in range(n)]


def mat_N(A, t):
    n = len(A)
    return [[(F1 if i == j else F0) + t * A[i][j] - F1 for j in range(n)] for i in range(n)]


def solve_stationary(L):
    """Unique stationary probability m^T L = m^T, sum m = 1."""
    n = len(L)
    B = [[L[j][i] - (F1 if i == j else F0) for j in range(n)] for i in range(n)]
    B[n - 1] = [F1] * n
    rhs = [F0] * (n - 1) + [F1]
    m = mat_solve(B, rhs)
    # Verify exact stationarity
    mL = [sum((m[i] * L[i][j] for i in range(n)), F0) for j in range(n)]
    assert mL == m, "Stationarity check failed"
    assert sum(m, F0) == F1, "Stationary sum != 1"
    return m


# ---------------------------------------------------------------------------
# Exact polynomial arithmetic in Q[t] (for Sturm/gcd square-free root checks)
# ---------------------------------------------------------------------------

def poly_trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def poly_eval(p, x):
    val = F0
    for c in reversed(p):
        val = val * x + c
    return val


def poly_deriv(p):
    if len(p) <= 1:
        return [F0]
    return [Fraction(i, 1) * p[i] for i in range(1, len(p))]


def poly_divmod(a, b):
    a = poly_trim(a)
    b = poly_trim(b)
    if b == [F0]:
        raise ZeroDivisionError("poly_divmod by zero")
    da = len(a) - 1
    db = len(b) - 1
    if da < db:
        return [F0], a
    q = [F0] * (da - db + 1)
    r = list(a)
    lb = b[-1]
    for i in range(da - db, -1, -1):
        coef = fdiv(r[i + db], lb)
        q[i] = coef
        if coef != 0:
            for j in range(db + 1):
                r[i + j] -= coef * b[j]
    return poly_trim(q), poly_trim(r)


def poly_gcd(a, b):
    a = poly_trim(a)
    b = poly_trim(b)
    while b != [F0]:
        _, r = poly_divmod(a, b)
        a, b = b, r
    lc = a[-1]
    return [fdiv(c, lc) for c in a]


def interpolate_det_I_plus_tA(A):
    """Exact polynomial p(t) = det(I + t A) via Lagrange interpolation at t = 0, 1, ..., n."""
    n = len(A)
    xs = [Fraction(k, 1) for k in range(n + 1)]
    ys = [mat_det(mat_M(A, x)) for x in xs]
    # Newton divided differences -> monomial basis
    dd = list(ys)
    coeffs_newton = [dd[0]]
    for j in range(1, n + 1):
        for i in range(n, j - 1, -1):
            dd[i] = fdiv(dd[i] - dd[i - 1], xs[i] - xs[i - j])
        coeffs_newton.append(dd[j])
    # Convert Newton basis to power basis
    p = [F0] * (n + 1)
    basis = [F1]
    for j in range(n + 1):
        cj = coeffs_newton[j]
        for k in range(len(basis)):
            p[k] += cj * basis[k]
        # multiply basis by (t - xs[j])
        new_b = [F0] * (len(basis) + 1)
        for k in range(len(basis)):
            new_b[k] -= xs[j] * basis[k]
            new_b[k + 1] += basis[k]
        basis = new_b
    p = poly_trim(p)
    # Cross-check at t = -1 and t = n + 2
    for tc in [Fraction(-1, 1), Fraction(n + 2, 1)]:
        assert poly_eval(p, tc) == mat_det(mat_M(A, tc))
    return p


# ---------------------------------------------------------------------------
# Graph constructors & exact structural checkers
# ---------------------------------------------------------------------------

def adj_from_edges(n, edges):
    A = mat_zero(n)
    for u, v in edges:
        A[u][v] = F1
    return A


def make_circulant(n, shifts):
    A = mat_zero(n)
    for i in range(n):
        for s in shifts:
            A[i][(i + s) % n] = F1
    return A


def make_blowup(B, fibers):
    sizes = [len(F) for F in fibers]
    n = sum(sizes)
    A = mat_zero(n)
    offs = [0]
    for s in sizes[:-1]:
        offs.append(offs[-1] + s)
    for bi, F in enumerate(fibers):
        o = offs[bi]
        for i in range(sizes[bi]):
            for j in range(sizes[bi]):
                A[o + i][o + j] = F[i][j]
    for bi in range(len(fibers)):
        for bj in range(len(fibers)):
            if B[bi][bj] != 0:
                for i in range(sizes[bi]):
                    for j in range(sizes[bj]):
                        A[offs[bi] + i][offs[bj] + j] = F1
    return A


def make_Tk(k):
    return [[F1 if i < j else F0 for j in range(k)] for i in range(k)]


def make_crown(k):
    n = 2 * k
    A = mat_zero(n)
    for i in range(k):
        for j in range(k):
            if i != j:
                A[i][k + j] = F1
            else:
                A[k + j][i] = F1
    return A


def make_k_orbit_from_S(k, m, S):
    n = k * m
    A = mat_zero(n)
    for a in range(k):
        for b in range(k):
            for x in range(m):
                for s in S[a][b]:
                    A[a * m + x][b * m + ((x + s) % m)] = F1
    return A


def is_qfree3(A):
    n = len(A)
    for i in range(n):
        if A[i][i] != 0:
            return False
    for i in range(n):
        for j in range(i + 1, n):
            if A[i][j] + A[j][i] > F1:
                return False
    A2 = mat_mul(A, A)
    for i in range(n):
        for j in range(n):
            if A2[i][j] != 0 and A[j][i] != 0:
                return False
    return True


def is_strongly_connected(A):
    n = len(A)
    for M in (A, mat_transpose(A)):
        seen = {0}
        stack = [0]
        while stack:
            u = stack.pop()
            for v in range(n):
                if M[u][v] != 0 and v not in seen:
                    seen.add(v)
                    stack.append(v)
        if len(seen) < n:
            return False
    return True


def is_saturated(A):
    n = len(A)
    A2 = mat_mul(A, A)
    for i in range(n):
        for j in range(n):
            if i != j and A[i][j] == 0 and A[j][i] == 0:
                if A2[i][j] == 0 or A2[j][i] == 0:
                    return False
    return True


# ---------------------------------------------------------------------------
# Exact rational minimax LP solver via primal-dual simplex (for small n)
# ---------------------------------------------------------------------------

def exact_simplex_min(c, A_ub, b_ub):
    """Exact Phase-I / Phase-II Simplex for: min c^T x s.t. A_ub x <= b_ub, x >= 0.
    For our CH minimax problem: min 1^T x s.t. M x >= 1, x >= 0, so -M x <= -1.
    We convert M x - s = 1, x >= 0, s >= 0 with artificial variables a >= 0.
    """
    m = len(b_ub)
    n = len(c)
    # Use Phase-I for M x - s + a = 1 (here A_ub = -M, b_ub = -1)
    M = [[-A_ub[i][j] for j in range(n)] for i in range(m)]
    rhs = [-b_ub[i] for i in range(m)]
    # Variables: x_0..x_{n-1}, s_0..s_{m-1}, a_0..a_{m-1}
    total = n + 2 * m
    # Tableau: m constraint rows + 1 objective row, width total + 1
    tab = [[F0 for _ in range(total + 1)] for _ in range(m + 1)]
    basis = []
    for i in range(m):
        for j in range(n):
            tab[i][j] = M[i][j]
        tab[i][n + i] = -F1
        tab[i][n + m + i] = F1
        tab[i][total] = rhs[i]
        basis.append(n + m + i)

    def pivot(pr, pc):
        pv = tab[pr][pc]
        for j in range(total + 1):
            tab[pr][j] = fdiv(tab[pr][j], pv)
        for i in range(m + 1):
            if i != pr and tab[i][pc] != 0:
                fac = tab[i][pc]
                for j in range(total + 1):
                    tab[i][j] -= fac * tab[pr][j]
        basis[pr] = pc

    def run_simplex(allowed_cols):
        while True:
            # Bland's rule: smallest index with negative reduced cost
            pc = None
            for j in allowed_cols:
                if tab[m][j] < 0:
                    pc = j
                    break
            if pc is None:
                return
            pr = None
            best_ratio = None
            for i in range(m):
                aij = tab[i][pc]
                if aij > 0:
                    ratio = fdiv(tab[i][total], aij)
                    if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[i] < basis[pr]):
                        best_ratio = ratio
                        pr = i
            assert pr is not None, "Unbounded LP"
            pivot(pr, pc)

    # Phase I: minimize sum a_i
    for j in range(total + 1):
        tab[m][j] = F0
    for i in range(m):
        tab[m][n + m + i] = F1
    for i in range(m):
        for j in range(total + 1):
            tab[m][j] -= tab[i][j]
    run_simplex(list(range(total)))
    assert tab[m][total] == 0, "Infeasible LP in Phase I"

    # Pivot out any artificials still in basis at level 0
    for i in range(m):
        if basis[i] >= n + m:
            for j in range(n + m):
                if tab[i][j] != 0:
                    pivot(i, j)
                    break

    # Phase II: minimize c^T x
    for j in range(total + 1):
        tab[m][j] = F0
    for j in range(n):
        tab[m][j] = c[j]
    for i in range(m):
        bi = basis[i]
        if bi < n and c[bi] != 0:
            fac = c[bi]
            for j in range(total + 1):
                tab[m][j] -= fac * tab[i][j]
    run_simplex(list(range(n + m)))

    x = [F0] * n
    for i in range(m):
        if basis[i] < n:
            x[basis[i]] = tab[i][total]
    # Dual variables y_i are the reduced costs on slack columns s_i (since -s_i has +y_i in row m)
    y = [tab[m][n + i] for i in range(m)]
    return x, y


def exact_minimax_cert(A, t):
    """Exact certified minimax value v(t) and saddle (w*, p*) with full primal-dual verification."""
    n = len(A)
    M = mat_M(A, t)
    negM = [[-M[i][j] for j in range(n)] for i in range(n)]
    x, y = exact_simplex_min([F1] * n, negM, [-F1] * n)
    # Verify primal feasibility: x >= 0, M x >= 1
    assert all(xi >= 0 for xi in x), "Primal x < 0"
    Mx = mat_vec(M, x)
    assert all(v >= F1 for v in Mx), "Primal M x < 1"
    # Verify dual feasibility: y >= 0, M^T y <= 1
    assert all(yi >= 0 for yi in y), "Dual y < 0"
    MTy = mat_vec(mat_transpose(M), y)
    assert all(v <= F1 for v in MTy), "Dual M^T y > 1"
    # Verify strong duality: sum x == sum y
    sig_star = sum(x, F0)
    assert sig_star == sum(y, F0) and sig_star > 0, "Strong duality failed"
    v = fdiv(F1, sig_star)
    w = [xi * v for xi in x]
    p = [yi * v for yi in y]
    assert sum(w, F0) == F1 and sum(p, F0) == F1
    return v, w, p, sig_star


# ---------------------------------------------------------------------------
# Stationary C(t), Kemeny-Snell C'(t), U1(t), U2(t) exact evaluators
# ---------------------------------------------------------------------------

def exact_stationary_bundle(A, t, M_override=None):
    n = len(A)
    M = M_override if M_override is not None else mat_M(A, t)
    ones = [F1] * n
    x = mat_solve(M, ones)
    y = mat_solve(mat_transpose(M), ones)
    assert all(xi > 0 for xi in x), "x(t) not strictly positive"
    sigma = sum(x, F0)
    L = [[M[i][j] * x[j] for j in range(n)] for i in range(n)]
    m = solve_stationary(L)
    assert all(mi > 0 for mi in m), "m(t) not strictly positive"
    h = [fdiv(m[i], x[i]) for i in range(n)]
    # Check M^T m == h
    assert mat_vec(mat_transpose(M), m) == h
    C = dot(m, mat_vec(M, m))
    assert C == sum((x[i] * h[i] * h[i] for i in range(n)), F0)
    # Cauchy-Schwarz: 1 <= sigma * C
    assert sigma * C >= F1
    # Exact Kemeny-Snell derivative t C'(t) when M = I + t A (for general M_override, skip derivative)
    Minv_x = mat_solve(M, x)
    r = [Minv_x[i] * h[i] - x[i] * m[i] for i in range(n)]
    assert sum(r, F0) == F0
    # Z = (I - L + 1 m^T)^{-1}, L^# = Z - 1 m^T
    Z_mat = [[(F1 if i == j else F0) - L[i][j] + m[j] for j in range(n)] for i in range(n)]
    Z = mat_inv(Z_mat)
    L_sharp = [[Z[i][j] - m[j] for j in range(n)] for i in range(n)]
    h_sq = [hi * hi for hi in h]
    t_C_prime = C - dot(h_sq, Minv_x) + F2 * dot(r, mat_vec(L_sharp, h))
    C_prime = fdiv(t_C_prime, t)
    return dict(x=x, y=y, sigma=sigma, m=m, h=h, C=C, C_prime=C_prime, yx=dot(y, x), Minv_x=Minv_x, r=r, L_sharp=L_sharp)


# ---------------------------------------------------------------------------
# Named witness catalog
# ---------------------------------------------------------------------------

EDGES_G5_POLE = [(0, 1), (0, 4), (1, 2), (4, 2), (2, 3), (3, 0)]

EDGES_G6_CNEG = [(0, 1), (0, 2), (1, 3), (2, 3), (3, 5), (4, 1), (4, 2), (5, 0), (5, 4)]

EDGES_G8_SAT_FLIP = [
    (0, 1), (0, 2), (1, 2), (1, 4), (2, 3), (3, 4), (3, 5), (3, 6),
    (4, 5), (4, 7), (5, 0), (5, 6), (5, 7), (6, 0), (6, 1), (6, 7),
    (7, 0), (7, 2),
]

EDGES_G10_POLE23 = [
    (0, 1), (0, 4), (1, 2), (1, 4), (2, 3), (2, 6), (3, 0), (3, 4),
    (3, 7), (4, 5), (5, 6), (5, 9), (6, 0), (6, 7), (7, 1), (7, 8),
    (8, 2), (8, 9), (9, 0), (9, 3),
]

EDGES_G10_CNEG23 = [
    (0, 1), (0, 3), (1, 2), (1, 5), (2, 3), (2, 5), (2, 6), (3, 4),
    (4, 5), (4, 8), (5, 6), (5, 9), (6, 0), (6, 7), (7, 1), (7, 8),
    (8, 2), (8, 9), (9, 0), (9, 3),
]

S_G14_SAT_REMPOLE = [[[1], [2, 3, 4]], [[0, 1], [6]]]

M4_INT = [
    [0, 6, 4, 3],
    [3, 0, 10, 2],
    [1, 0, 0, 8],
    [4, 0, 0, 0],
]

K_ASTRA = [
    [Fraction(12, 1), Fraction(-66, 1), Fraction(53, 1)],
    [Fraction(135, 1), Fraction(12, 1), Fraction(-148, 1)],
    [Fraction(-115, 1), Fraction(98, 1), Fraction(16, 1)],
]


# ---------------------------------------------------------------------------
# SUITE 1: Continuous Homotopy & Discrete Resolvent Bridges + Riccati Laws
# ---------------------------------------------------------------------------

def run_suite_1():
    print("[Suite 1] Continuous Homotopy Calculus, Discrete Resolvent Bridges, & Riccati Laws...")
    C4 = make_circulant(4, [1])
    C5 = make_circulant(5, [1])
    I72 = make_circulant(7, [1, 2])
    I103 = make_circulant(10, [1, 2, 3])
    C4_C4 = make_blowup(C4, [C4, mat_zero(1), mat_zero(1), mat_zero(1)])
    Crown3 = make_crown(3)
    Crown5 = make_crown(5)
    G5 = adj_from_edges(5, EDGES_G5_POLE)
    G8 = adj_from_edges(8, EDGES_G8_SAT_FLIP)
    G10p = adj_from_edges(10, EDGES_G10_POLE23)
    G10c = adj_from_edges(10, EDGES_G10_CNEG23)

    graphs = [
        ("C4", C4), ("C5", C5), ("I(7,2)", I72), ("I(10,3)", I103),
        ("C4[C4,1^3]", C4_C4), ("Crown_3", Crown3), ("Crown_5", Crown5),
        ("G5_pole", G5), ("G8_sat_flip", G8), ("G10_pole23", G10p), ("G10_cneg23", G10c),
    ]
    for name, A in graphs:
        assert is_qfree3(A), f"{name} not QFree(3)"
        assert is_strongly_connected(A), f"{name} not strong"
        n = len(A)
        ones = [F1] * n
        for a, b in [(F2, F3), (Fraction(5, 2), F3)]:
            Ma_inv = mat_inv(mat_M(A, a))
            Mb_inv = mat_inv(mat_M(A, b))
            # Exact matrix bridge: b M(b)^{-1} - a M(a)^{-1} == (b - a) M(a)^{-1} M(b)^{-1} == (b - a) M(b)^{-1} M(a)^{-1}
            lhs_mat = mat_add(Mb_inv, Ma_inv, b, -a)
            rhs1 = mat_scale(mat_mul(Ma_inv, Mb_inv), b - a)
            rhs2 = mat_scale(mat_mul(Mb_inv, Ma_inv), b - a)
            assert lhs_mat == rhs1 == rhs2, f"Matrix resolvent bridge failed on {name}"
            xa = mat_vec(Ma_inv, ones)
            ya = mat_vec(mat_transpose(Ma_inv), ones)
            xb = mat_vec(Mb_inv, ones)
            yb = mat_vec(mat_transpose(Mb_inv), ones)
            siga = sum(xa, F0)
            sigb = sum(xb, F0)
            # Exact scalar bridge: b sig(b) - a sig(a) == (b - a) y(a)^T x(b) == (b - a) y(b)^T x(a)
            assert b * sigb - a * siga == (b - a) * dot(ya, xb) == (b - a) * dot(yb, xa)

        # Verify exact differential laws (t x)' = M^{-1} x, (t sigma)' = y^T x, (t sigma)'' = (2/t)(y^T M^{-1} x - y^T x)
        # via exact rational 2nd-order Taylor remainder O(h^3) at t = 3
        t0 = F3
        M0_inv = mat_inv(mat_M(A, t0))
        x0 = mat_vec(M0_inv, ones)
        y0 = mat_vec(mat_transpose(M0_inv), ones)
        sig0 = sum(x0, F0)
        Minv_x0 = mat_vec(M0_inv, x0)
        d1 = dot(y0, x0)
        d2 = fdiv(F2 * (dot(y0, Minv_x0) - d1), t0)
        h = Fraction(1, 100000)
        xp = mat_solve(mat_M(A, t0 + h), ones)
        xm = mat_solve(mat_M(A, t0 - h), ones)
        fp = (t0 + h) * sum(xp, F0)
        f0 = t0 * sig0
        fm = (t0 - h) * sum(xm, F0)
        # Centered differences vs exact d1, d2 (errors O(h^2))
        err1 = abs(fdiv(fp - fm, F2 * h) - d1)
        err2 = abs(fdiv(fp - F2 * f0 + fm, h * h) - d2)
        assert err1 < Fraction(1, 1000000), f"d1 check failed on {name}"
        assert err2 < Fraction(1, 100000), f"d2 check failed on {name}"

    # Exact zero-slack Riccati law on C4 and I(3d+1, d) for d = 1..5: 1/sig(3) == 3/(2 sig(2)) - 1/(2n)
    for d in [1, 2, 3, 4, 5]:
        n = 3 * d + 1
        A = make_circulant(n, list(range(1, d + 1)))
        assert is_qfree3(A)
        sig2 = sum(mat_solve(mat_M(A, F2), [F1] * n), F0)
        sig3 = sum(mat_solve(mat_M(A, F3), [F1] * n), F0)
        assert sig2 == Fraction(3 * d + 1, 2 * d + 1)
        assert sig3 == F1
        assert fdiv(F1, sig3) == fdiv(F3, F2 * sig2) - Fraction(1, 2 * n)
        # Also verify exact edge-density formula: 1/sig(t) == 1/n + t |E| / n^2
        edges = n * d
        for t in [Fraction(1, 2), F2, Fraction(5, 2), F3]:
            sigt = sum(mat_solve(mat_M(A, t), [F1] * n), F0)
            assert fdiv(F1, sigt) == Fraction(1, n) + t * Fraction(edges, n * n)

    # Exact all-k Riccati refutation on Crown_k = K_{k,k} - M (k = 3, 4, 5, 6): y^T x / sig^2 < 1 / (2k)
    for k in [3, 4, 5, 6]:
        A = make_crown(k)
        n = 2 * k
        assert is_qfree3(A) and is_strongly_connected(A)
        for t in [F2, Fraction(5, 2), F3]:
            x = mat_solve(mat_M(A, t), [F1] * n)
            y = mat_solve(mat_transpose(mat_M(A, t)), [F1] * n)
            assert all(v > 0 for v in x) and all(v > 0 for v in y)
            # Closed-form check: x_v = (t - 1) / (t^2(k-1) - 1), x_u = (t(k-1) - 1) / (t^2(k-1) - 1)
            den = t * t * Fraction(k - 1, 1) - F1
            xu = fdiv(t * Fraction(k - 1, 1) - F1, den)
            xv = fdiv(t - F1, den)
            assert x[0] == xu and x[k] == xv and y[0] == xv and y[k] == xu
            sig = sum(x, F0)
            ratio = fdiv(dot(y, x), sig * sig)
            # Exact closed form: (1 / (2k)) * (1 - ((xu - xv)/(xu + xv))^2)
            asym = fdiv(xu - xv, xu + xv)
            assert ratio == Fraction(1, n) * (F1 - asym * asym)
            assert ratio < Fraction(1, n)
    print("  [PASS] Suite 1: All matrix/scalar bridges, Taylor laws, zero-slack Riccati, and Crown_k refutations exact.")


# ---------------------------------------------------------------------------
# SUITE 2: Exact Pole, Sign-Flip, & Removable-Singularity Anatomy on [0, 3]
# ---------------------------------------------------------------------------

def run_suite_2():
    print("[Suite 2] Exact Pole, Sign-Flip, & Removable-Singularity Witnesses on [0, 3] and [2, 3]...")

    # 1. G5_pole: n=5, xy2+ & xy3+, exact det(I + t A) = 1 - 2 t^4, genuine pole at 2^{-1/4} in (84/100, 85/100)
    G5 = adj_from_edges(5, EDGES_G5_POLE)
    assert is_qfree3(G5) and is_strongly_connected(G5)
    for t in [F2, F3]:
        assert all(v > 0 for v in mat_solve(mat_M(G5, t), [F1] * 5))
        assert all(v > 0 for v in mat_solve(mat_transpose(mat_M(G5, t)), [F1] * 5))
    p5 = interpolate_det_I_plus_tA(G5)
    assert p5 == [F1, F0, F0, F0, Fraction(-2, 1)], f"Unexpected G5 det poly: {p5}"
    assert poly_eval(p5, Fraction(84, 100)) > 0 and poly_eval(p5, Fraction(85, 100)) < 0
    # Genuine pole check: adjugate(I + tA)*1 at t^4 = 1/2 is nonzero!
    # Directly verify x_0(t) = (1 - t + t^2 - t^3)/(1 - 2 t^4) at t = 2 and t = 3, and numerator at t=84/100 > 0
    for t in [F2, F3]:
        x5 = mat_solve(mat_M(G5, t), [F1] * 5)
        num0 = F1 - t + t * t - t * t * t
        # Wait: verify exact rational formula for x_0(t) at t=2, 3:
        # Row equations: x0 + t(x1+x4)=1, x1+t x2=1, x4+t x2=1, x2+t x3=1, x3+t x0=1
        # => x1=x4=1-t x2, x2=1-t x3, x3=1-t x0 => x0 + 2t(1 - t(1 - t(1 - t x0))) = 1
        # => (1 - 2 t^4) x0 = 1 - 2t + 2t^2 - 2t^3!
        assert x5[0] == fdiv(F1 - F2 * t + F2 * t * t - F2 * t * t * t, F1 - F2 * t ** 4)
    # Check numerator at t = 2^{-1/4}: on (0.84, 0.85), 1 - 2t + 2t^2 - 2t^3 < -0.45 < 0 (strictly negative, no cancellation!)
    for ts in [Fraction(84, 100), Fraction(85, 100)]:
        num = F1 - F2 * ts + F2 * ts * ts - F2 * ts ** 3
        assert num < Fraction(-2, 5)
    # Sign flip of x_0(t) across t = 2^{-1/4}
    assert mat_solve(mat_M(G5, Fraction(84, 100)), [F1] * 5)[0] < 0
    assert mat_solve(mat_M(G5, Fraction(85, 100)), [F1] * 5)[0] > 0

    # 2. G8_sat_flip: n=8, SATURATED, xy3+, yet BOTH x(2) and y(2) have negative entries!
    G8 = adj_from_edges(8, EDGES_G8_SAT_FLIP)
    assert is_qfree3(G8) and is_strongly_connected(G8) and is_saturated(G8)
    x8_3 = mat_solve(mat_M(G8, F3), [F1] * 8)
    y8_3 = mat_solve(mat_transpose(mat_M(G8, F3)), [F1] * 8)
    x8_2 = mat_solve(mat_M(G8, F2), [F1] * 8)
    y8_2 = mat_solve(mat_transpose(mat_M(G8, F2)), [F1] * 8)
    assert all(v > 0 for v in x8_3) and all(v > 0 for v in y8_3)
    assert min(x8_2) == Fraction(-9, 271) < 0 and min(y8_2) == Fraction(-9, 271) < 0

    # 3. G10_pole23: n=10, strong QFree(3), xy3+, genuine pole INSIDE (2, 3) & y(t)^T x(t) < 0 in (2, 3)!
    G10p = adj_from_edges(10, EDGES_G10_POLE23)
    assert is_qfree3(G10p) and is_strongly_connected(G10p)
    x10_3 = mat_solve(mat_M(G10p, F3), [F1] * 10)
    y10_3 = mat_solve(mat_transpose(mat_M(G10p, F3)), [F1] * 10)
    assert all(v > 0 for v in x10_3) and all(v > 0 for v in y10_3)
    # Exact sign change of det(I + t A) between t = 2191/1000 and t = 2192/1000 (pole at ~2.191060)
    d_lo = mat_det(mat_M(G10p, Fraction(2191, 1000)))
    d_hi = mat_det(mat_M(G10p, Fraction(2192, 1000)))
    assert d_lo * d_hi < 0, "Expected det sign change in (2.191, 2.192)"
    # Genuine pole: exact blow-up & sign flip of x(t) across (2.191, 2.192)
    x_lo = mat_solve(mat_M(G10p, Fraction(2191, 1000)), [F1] * 10)
    x_hi = mat_solve(mat_M(G10p, Fraction(2192, 1000)), [F1] * 10)
    assert max(abs(v) for v in x_lo) > Fraction(100, 1) and max(abs(v) for v in x_hi) > Fraction(20, 1)
    assert any(x_lo[i] * x_hi[i] < 0 and abs(x_lo[i]) > Fraction(100, 1) and abs(x_hi[i]) > Fraction(20, 1) for i in range(10))
    # Also exact y(t)^T x(t) < 0 inside (2, 3) at t = 43/20 = 2.15!
    t_neg = Fraction(43, 20)
    xt = mat_solve(mat_M(G10p, t_neg), [F1] * 10)
    yt = mat_solve(mat_transpose(mat_M(G10p, t_neg)), [F1] * 10)
    assert dot(yt, xt) < Fraction(-3, 1)

    # 4. G14_sat_rempole: n=14, SATURATED 2-orbit on Z_7 x {0, 1}, xy3+, removable double pole in (203/100, 204/100)!
    G14 = make_k_orbit_from_S(2, 7, S_G14_SAT_REMPOLE)
    assert is_qfree3(G14) and is_strongly_connected(G14) and is_saturated(G14)
    x14_3 = mat_solve(mat_M(G14, F3), [F1] * 14)
    y14_3 = mat_solve(mat_transpose(mat_M(G14, F3)), [F1] * 14)
    assert all(v > 0 for v in x14_3) and all(v > 0 for v in y14_3)
    # Exact 2x2 orbit-quotient matrix Mbar(t) = [[1 + t, 3 t], [2 t, 1 + t]] has det = 1 + 2t - 5 t^2 < 0 on ALL of [2, 3]!
    # And X(t) = ((1 - 2t)/(1 + 2t - 5t^2), (1 - t)/(1 + 2t - 5t^2)) > 0 on ALL of [2, 3]!
    for t in [F2, Fraction(203, 100), Fraction(204, 100), Fraction(5, 2), F3]:
        Mbar = [[F1 + t, F3 * t], [F2 * t, F1 + t]]
        Xbar = mat_solve(Mbar, [F1, F1])
        Ybar = mat_solve(mat_transpose(Mbar), [F1, F1])
        assert all(v > 0 for v in Xbar) and all(v > 0 for v in Ybar)
        # Check exact lift matches full 14x14 solve at t = 2 and t = 3
        if t in (F2, F3):
            x_full = mat_solve(mat_M(G14, t), [F1] * 14)
            assert x_full[:7] == [Xbar[0]] * 7 and x_full[7:] == [Xbar[1]] * 7
    # Exact polynomial det(I + t G14) -> divide out Mbar factor, take square-free part via gcd(P, P') -> sign change in (203/100, 204/100)!
    p14 = interpolate_det_I_plus_tA(G14)
    g14 = poly_gcd(p14, poly_deriv(p14))
    assert len(g14) > 1, "Expected repeated factor (multiplicity >= 2) in det(I + t G14)"
    sqfree, rem = poly_divmod(p14, g14)
    assert rem == [F0]
    # Remove the 2x2 quotient factor (1 + 2t - 5 t^2) to isolate the orthogonal Fourier modes
    q_orb = [F1, F2, Fraction(-5, 1)]
    non_triv, rem2 = poly_divmod(sqfree, q_orb)
    assert rem2 == [F0]
    assert poly_eval(non_triv, Fraction(203, 100)) * poly_eval(non_triv, Fraction(204, 100)) < 0
    print("  [PASS] Suite 2: Certified G5_pole (2^{-1/4}), G8_sat_flip (-9/271), G10_pole23 (genuine in (2,3)), G14_sat_rempole (removable double root in (2,3)).")


# ---------------------------------------------------------------------------
# SUITE 3: Pole-Free Minimax Flow v(t), Two-Sided Sandwich, & Continuous CH(t)
# ---------------------------------------------------------------------------

def run_suite_3():
    print("[Suite 3] Pole-Free Minimax Flow v(t), Exact Two-Sided Sandwich, & Continuous CH(t) Thresholds...")
    C4 = make_circulant(4, [1])
    I72 = make_circulant(7, [1, 2])
    C4_T2 = make_blowup(C4, [make_Tk(2)] * 4)
    Crown3 = make_crown(3)
    G8 = adj_from_edges(8, EDGES_G8_SAT_FLIP)
    G10p = adj_from_edges(10, EDGES_G10_POLE23)

    # 1. Exact two-sided discrete sandwich: (3/2) v(2) - (1/2) p3^T w2 <= v(3) <= (3/2) v(2) - (1/2) p2^T w3
    for name, A in [("C4", C4), ("I(7,2)", I72), ("C4[T2]", C4_T2), ("Crown_3", Crown3), ("G8_sat_flip", G8), ("G10_pole23", G10p)]:
        v2, w2, p2, _ = exact_minimax_cert(A, F2)
        v3, w3, p3, _ = exact_minimax_cert(A, F3)
        lo = Fraction(3, 2) * v2 - Fraction(1, 2) * dot(p3, w2)
        hi = Fraction(3, 2) * v2 - Fraction(1, 2) * dot(p2, w3)
        assert lo <= v3 <= hi, f"Two-sided sandwich failed on {name}"
        if name in ("C4", "I(7,2)", "Crown_3"):
            assert lo == v3 == hi, f"Expected exact zero-slack sandwich on {name}"
        # Check universal 6-line bound v(t) <= (2t/5) - ((2t-3)/5) ||w*||_2^2 at t=2 and t=5/2
        for t in [F2, Fraction(5, 2)]:
            vt, wt, _, _ = exact_minimax_cert(A, t)
            w2_norm = dot(wt, wt)
            bound = fdiv(F2 * t - (F2 * t - F3) * w2_norm, Fraction(5, 1))
            assert vt <= bound, f"6-line bound failed on {name} at t={t}"
            if name == "C4" and t == F2:
                assert vt == bound == Fraction(3, 4)
            if t == Fraction(5, 2):
                assert vt < F1  # Unconditional CH(5/2)

    # 2. C4[T2] across its smooth resolvent pole t = 1 + sqrt(2) in (2.41, 2.42): v(t) = (1+t)/4 identically for t >= 1!
    assert mat_det(mat_M(C4_T2, Fraction(241, 100))) * mat_det(mat_M(C4_T2, Fraction(242, 100))) < 0
    for t in [F1, F2, Fraction(241, 100), Fraction(242, 100), F3]:
        vt, wt, pt, _ = exact_minimax_cert(C4_T2, t)
        assert vt == fdiv(F1 + t, F4)

    # 3. G10_pole23 across its genuine smooth pole in (2.19, 2.20): v(t) is strictly increasing, Lipschitz, pole-free!
    v_seq = []
    t_seq = [F2, Fraction(219, 100), Fraction(220, 100), F3]
    for t in t_seq:
        vt, _, _, _ = exact_minimax_cert(G10p, t)
        v_seq.append(vt)
    for k in range(len(t_seq) - 1):
        dt = t_seq[k + 1] - t_seq[k]
        dv = v_seq[k + 1] - v_seq[k]
        assert F0 <= dv <= dt  # 1-Lipschitz nondecreasing
        assert fdiv(v_seq[k + 1], t_seq[k + 1]) <= fdiv(v_seq[k], t_seq[k])  # v(t)/t nonincreasing

    # 4. Exact golden-ratio-squared hereditary threshold t <= (3 + sqrt(5))/2:
    # Verify (2t - 1) / (t(t - 1)) >= 1 <=> t^2 - 3t + 1 <= 0, certifying rational t = 2618/1000 < phi^2 < 2619/1000
    t_lo = Fraction(2618, 1000)
    t_hi = Fraction(2619, 1000)
    assert t_lo * t_lo - F3 * t_lo + F1 < 0 and fdiv(F2 * t_lo - F1, t_lo * (t_lo - F1)) > F1
    assert t_hi * t_hi - F3 * t_hi + F1 > 0

    # 5. Exhaustive exact zero-float verification of v_D(t) <= (1 + t)/4 on ALL strong QFree(3) digraphs of orders n=4, 5!
    # Enumerate all strong QFree(3) digraphs with vertex 0 having O_0=[1..d], R_0=[d+1..d+r], I_0=[d+r+1..n-1]
    ts_env = [Fraction(1, 4), Fraction(1, 2), F1, Fraction(3, 2), F2, Fraction(5, 2), F3]
    total_checked = 0
    for n in [4, 5]:
        for d in range(1, n - 2):
            for r in range(1, n - d - 1):
                A = mat_zero(n)
                for j in range(1, 1 + d):
                    A[0][j] = F1
                for j in range(1 + d + r, n):
                    A[j][0] = F1
                rem_pairs = []
                for i in range(1, n):
                    for j in range(i + 1, n):
                        if 1 <= i <= d and j >= 1 + d + r:
                            rem_pairs.append((i, j, (0, -1)))
                        else:
                            rem_pairs.append((i, j, (0, 1, -1)))

                def rec(idx):
                    nonlocal total_checked
                    if idx == len(rem_pairs):
                        if is_strongly_connected(A):
                            assert is_qfree3(A)
                            total_checked += 1
                            for t in ts_env:
                                vt, _, _, _ = exact_minimax_cert(A, t)
                                assert vt <= fdiv(F1 + t, F4)
                        return
                    u, v, opts = rem_pairs[idx]
                    for opt in opts:
                        if opt == 0:
                            rec(idx + 1)
                        elif opt == 1:
                            if not any(A[v][w] != 0 and A[w][u] != 0 for w in range(n)):
                                A[u][v] = F1
                                rec(idx + 1)
                                A[u][v] = F0
                        else:
                            if not any(A[u][w] != 0 and A[w][v] != 0 for w in range(n)):
                                A[v][u] = F1
                                rec(idx + 1)
                                A[v][u] = F0

                rec(0)
    assert total_checked == 28, f"Expected 1 + 27 = 28 strong QFree(3) digraphs at n=4,5, got {total_checked}"
    print(f"  [PASS] Suite 3: Certified two-sided sandwich, C4[T2]/G10_pole23 pole-free flow, phi^2 threshold, and exhaustive n=4,5 ({total_checked} graphs) v(t)<=(1+t)/4.")


# ---------------------------------------------------------------------------
# SUITE 4: Minimal-Support Analyticity, Complete Monotonicity of B(t), & PF t_crit
# ---------------------------------------------------------------------------

def run_suite_4():
    print("[Suite 4] Complete Monotonicity of B(t), Perron-Frobenius t_crit Law, & Sharpness Witness M4_Bpos_flip...")

    # 1. Exact analytical check on directed 3-cycle C3 (minimal CH(3) failure in QFree(2)):
    # A is circulant(3, [1]) (1-regular, oriented), M(t) x = 1 => x(t) = (1/(1+t)) 1, sigma(t) = 3/(1+t), t_crit = 2 EXACTLY!
    A3 = make_circulant(3, [1])
    B3_3 = mat_inv(mat_N(A3, F3))
    assert B3_3[0] == [Fraction(2, 7), Fraction(1, 7), Fraction(4, 7)]
    assert all(B3_3[i][j] > 0 for i in range(3) for j in range(3))
    u3 = mat_vec(B3_3, [F1] * 3)
    v3 = mat_vec(mat_transpose(B3_3), [F1] * 3)
    T3 = sum(u3, F0)
    assert T3 == F3
    # Exact Perron-Frobenius eigenvector x* = (1/3) 1 of B(3) A with eigenvalue 1/(3 - t_crit) = 1:
    x_star = [Fraction(1, 3)] * 3
    y_star = [Fraction(1, 3)] * 3
    BA3 = mat_mul(B3_3, A3)
    assert mat_vec(BA3, x_star) == x_star  # rho(B(3)A) = 1 = 1/(3 - 2)
    # Exact coupling identities:
    # (t_crit / (3 - t_crit)) x* + B(3) x* == u(3)
    lhs_vec = [F2 * x_star[i] + mat_vec(B3_3, x_star)[i] for i in range(3)]
    assert lhs_vec == u3
    # 3 / (3 - t_crit) == T(3) + 1 - v(3)^T x* == T(3) + 1 - u(3)^T y*
    assert F3 == T3 + F1 - dot(v3, x_star) == T3 + F1 - dot(u3, y_star)
    # Verify exact Neumann / complete monotonicity derivatives (-1)^k B^{(k)}(t) = k! B(t) (A B(t))^k > 0 at t = 5/2
    t_mid = Fraction(5, 2)
    Bt = mat_inv(mat_N(A3, t_mid))
    assert all(Bt[i][j] > 0 for i in range(3) for j in range(3))
    ABt = mat_mul(A3, Bt)
    B1 = mat_scale(mat_mul(Bt, ABt), -F1)
    B2 = mat_scale(mat_mul(Bt, mat_mul(ABt, ABt)), F2)
    B3_d = mat_scale(mat_mul(Bt, mat_mul(ABt, mat_mul(ABt, ABt))), Fraction(-6, 1))
    assert all(B1[i][j] < 0 and B2[i][j] > 0 and B3_d[i][j] < 0 for i in range(3) for j in range(3))
    # Verify exact rational Taylor check of B(t + h) vs B(t) + h B1 + (h^2/2) B2 + (h^3/6) B3_d
    h = Fraction(1, 1000)
    Bth = mat_inv(mat_N(A3, t_mid + h))
    for i in range(3):
        for j in range(3):
            approx = Bt[i][j] + h * B1[i][j] + fdiv(h * h, F2) * B2[i][j] + fdiv(h ** 3, Fraction(6, 1)) * B3_d[i][j]
            assert abs(Bth[i][j] - approx) < Fraction(1, 10 ** 9)

    # 2. Exact sharpness witness M4_Bpos_flip (4x4 oriented matrix A = M4_INT / 10):
    A4 = [[Fraction(M4_INT[i][j], 10) for j in range(4)] for i in range(4)]
    for i in range(4):
        assert A4[i][i] == 0
        for j in range(i + 1, 4):
            assert A4[i][j] >= 0 and A4[j][i] >= 0 and A4[i][j] + A4[j][i] <= F1
    B3_4 = mat_inv(mat_N(A4, F3))
    assert all(B3_4[i][j] > 0 for i in range(4) for j in range(4))
    assert min(B3_4[i][j] for i in range(4) for j in range(4)) == Fraction(1, 3)
    # Exact root localization of det(I + t A4 - J) in (29815/10000, 29816/10000)
    t_c_lo = Fraction(29815, 10000)
    t_c_hi = Fraction(29816, 10000)
    d_lo = mat_det(mat_N(A4, t_c_lo))
    d_hi = mat_det(mat_N(A4, t_c_hi))
    assert d_lo * d_hi < 0
    # Verify on (t_crit, 3]: B(t) > 0, x(t) > 0, y(t) > 0, sigma(t) < 1, C(t) > 1, and B'(t) = -B(t) A B(t) < 0!
    for t in [t_c_hi, Fraction(299, 100), F3]:
        Bt = mat_inv(mat_N(A4, t))
        assert all(Bt[i][j] > 0 for i in range(4) for j in range(4))
        dBt = mat_scale(mat_mul(Bt, mat_mul(A4, Bt)), -F1)
        assert all(dBt[i][j] < 0 for i in range(4) for j in range(4))
        bd = exact_stationary_bundle(A4, t)
        assert all(v > 0 for v in bd["x"]) and all(v > 0 for v in bd["y"])
        assert bd["sigma"] < F1 and bd["C"] > F1
    # Verify exact sign flip of x(t) inside [2, t_crit): at t = 2, x_1(2) < 0 strictly!
    x4_2 = mat_solve(mat_M(A4, F2), [F1] * 4)
    assert x4_2[1] < Fraction(-1, 5)
    # Verify exact coupling identity 3 B(3) A == I - B(3) + u(3) 1^T on M4_Bpos_flip
    u4 = mat_vec(B3_4, [F1] * 4)
    lhs_3BA = mat_scale(mat_mul(B3_4, A4), F3)
    rhs_3BA = [[(F1 if i == j else F0) - B3_4[i][j] + u4[i] for j in range(4)] for i in range(4)]
    assert lhs_3BA == rhs_3BA
    print("  [PASS] Suite 4: Certified complete monotonicity of B(t), PF t_crit identities, and sharpness witness M4_Bpos_flip.")


# ---------------------------------------------------------------------------
# SUITE 5: C(t) Laws, Kemeny-Snell C'(t), t=3 Phase Transition, & Non-Monotonicity
# ---------------------------------------------------------------------------

def run_suite_5():
    print("[Suite 5] Exact C(t) Laws, Kemeny-Snell C'(t), t=3 Phase Transition, & C'(t)<0 Refutations...")
    C4 = make_circulant(4, [1])
    I72 = make_circulant(7, [1, 2])
    Crown3 = make_crown(3)
    C4_C4 = make_blowup(C4, [C4, mat_zero(1), mat_zero(1), mat_zero(1)])
    G6 = adj_from_edges(6, EDGES_G6_CNEG)
    G10c = adj_from_edges(10, EDGES_G10_CNEG23)

    # 1. Exact general-t identities: C(t) = 1 + (t-2) m^T A m - m^T R m, 2-walk flux, U2(t), U1(t), and Kemeny-Snell C'(t)
    for name, A in [("C4", C4), ("I(7,2)", I72), ("Crown_3", Crown3), ("C4[C4,1^3]", C4_C4)]:
        n = len(A)
        R = [[F0 if (i == j or A[i][j] != 0 or A[j][i] != 0) else F1 for j in range(n)] for i in range(n)]
        for t in [F2, Fraction(5, 2), F3]:
            bd = exact_stationary_bundle(A, t)
            x, m, h, C = bd["x"], bd["m"], bd["h"], bd["C"]
            mAm = dot(m, mat_vec(A, m))
            mRm = dot(m, mat_vec(R, m))
            assert C == F1 + (t - F2) * mAm - mRm
            if t == F2:
                assert C == F1 - mRm < F1
                assert C <= Fraction(3, 4)
            # Exact general-t 2-walk flux conservation:
            # sum_{i->j} m_i m_j x(O_i \ I_j) == sum_{{i,j} in R} m_i m_j (x(O_i cap I_j) + x(O_j cap I_i))
            lhs_flux = F0
            rhs_flux = F0
            for i in range(n):
                for j in range(n):
                    if A[i][j] != 0:
                        mass = sum((x[k] for k in range(n) if A[i][k] != 0 and A[k][j] == 0), F0)
                        lhs_flux += m[i] * m[j] * mass
                    elif i < j and R[i][j] != 0:
                        m_ij = sum((x[k] for k in range(n) if A[i][k] != 0 and A[k][j] != 0), F0)
                        m_ji = sum((x[k] for k in range(n) if A[j][k] != 0 and A[k][i] != 0), F0)
                        rhs_flux += m[i] * m[j] * (m_ij + m_ji)
            assert lhs_flux == rhs_flux, f"2-walk flux failed on {name} at t={t}"

            # Exact general-t U2(t) = 1 - C(t) + sum_{{i,j} in R} x_i x_j (h_i - h_j)^2
            s = mat_vec(A, x)
            rx = mat_vec(R, x)
            U2 = sum((x[i] * h[i] * h[i] * (rx[i] - (t - F2) * s[i]) for i in range(n)), F0)
            ER2 = sum((x[i] * x[j] * (h[i] - h[j]) ** 2 for i in range(n) for j in range(i + 1, n) if R[i][j] != 0), F0)
            assert U2 == (F1 - C) + ER2, f"U2(t) identity failed on {name} at t={t}"

            # Exact general-t U1(t) = 1 - C(t) + E(t) where E(t) = (1/t) E_L[(Y^{-1}-1)(t - (t-1)Y - Z')]
            U1 = sum((m[i] * (rx[i] - (t - F2) * s[i]) for i in range(n)), F0)
            L = [[mat_M(A, t)[i][j] * x[j] for j in range(n)] for i in range(n)]
            E_t = F0
            for i in range(n):
                for j in range(n):
                    if L[i][j] != 0:
                        E_t += m[i] * L[i][j] * (fdiv(F1, h[i]) - F1) * (t - (t - F1) * h[i] - h[j])
            E_t = fdiv(E_t, t)
            assert U1 == (F1 - C) + E_t, f"U1(t) identity failed on {name} at t={t}"

            # Verify exact Kemeny-Snell C'(t) against exact rational centered difference
            eps = Fraction(1, 1000000)
            Cp = exact_stationary_bundle(A, t + eps)["C"]
            Cm = exact_stationary_bundle(A, t - eps)["C"]
            num_cp = fdiv(Cp - Cm, F2 * eps)
            assert abs(num_cp - bd["C_prime"]) < Fraction(1, 1000000), f"C'(t) mismatch on {name} at t={t}"

            # Balanced corollary: when x == y, t C'(t) == 1/sigma - ||x||_2^2 / sigma^2 > 0
            if bd["x"] == bd["y"]:
                sig = bd["sigma"]
                assert t * bd["C_prime"] == fdiv(F1, sig) - fdiv(dot(x, x), sig * sig) > 0

    # 2. Exact t = 3 phase transition of E(t)'s symmetric pairing kernel f_t(r, s) = (t-1)r^2 + (t r^2 - 2 r)s + (t - 1 - t r) s^2
    # Check exact factorization at s = t - 1: f_t(r, t - 1) == (t - 1)(1 - r)((t - 1)^2 - (t + 1) r)
    for t in [F2, Fraction(5, 2), Fraction(29, 10), F3, Fraction(7, 2)]:
        s = t - F1
        for r in [Fraction(1, 5), Fraction(1, 2), Fraction(9, 10), Fraction(99, 100)]:
            lhs_f = (t - F1) * r * r + (t * r * r - F2 * r) * s + (t - F1 - t * r) * s * s
            rhs_f = (t - F1) * (F1 - r) * ((t - F1) ** 2 - (t + F1) * r)
            assert lhs_f == rhs_f
        if t < F3:
            # Strictly negative for r just below 1!
            r_bad = fdiv((t - F1) ** 2 + (t + F1), F2 * (t + F1))  # midpoint of ((t-1)^2/(t+1), 1)
            assert F0 < r_bad < F1
            val_bad = (t - F1) * (F1 - r_bad) * ((t - F1) ** 2 - (t + F1) * r_bad)
            assert val_bad < 0

    # 3. Exact rational C'(t) < 0 refutation at n = 6 (t = 4/5) on G6_cneg (xy2+ & xy3+)
    assert is_qfree3(G6) and is_strongly_connected(G6)
    for t in [F2, F3]:
        assert all(v > 0 for v in mat_solve(mat_M(G6, t), [F1] * 6))
        assert all(v > 0 for v in mat_solve(mat_transpose(mat_M(G6, t)), [F1] * 6))
    bd6 = exact_stationary_bundle(G6, Fraction(4, 5))
    assert all(v > 0 for v in bd6["x"]) and all(v > 0 for v in bd6["y"])
    assert bd6["C_prime"] < Fraction(-4, 1)

    # 4. Exact rational C'(t) < 0 INSIDE (2, 3) at n = 10 on G10_cneg23 (xy3+): at t = 11/4 = 2.75!
    assert is_qfree3(G10c) and is_strongly_connected(G10c)
    assert all(v > 0 for v in mat_solve(mat_M(G10c, F3), [F1] * 10))
    assert all(v > 0 for v in mat_solve(mat_transpose(mat_M(G10c, F3)), [F1] * 10))
    t_cneg = Fraction(11, 4)
    bd10 = exact_stationary_bundle(G10c, t_cneg)
    assert all(v > 0 for v in bd10["x"]) and all(v > 0 for v in bd10["y"])
    assert bd10["C_prime"] < Fraction(-1, 40)  # approx -0.028618 < -0.025
    # Direct rational verification that C(11/4 + 1/1000) < C(11/4) strictly!
    bd10_p = exact_stationary_bundle(G10c, t_cneg + Fraction(1, 1000))
    assert bd10_p["C"] < bd10["C"]
    print("  [PASS] Suite 5: Certified C(t), 2-walk flux, U1/U2(t), Kemeny-Snell C'(t), t=3 E(t) phase transition, and G6/G10 C'<0 witnesses.")


# ---------------------------------------------------------------------------
# SUITE 6: Complete Exact Homotopy Audit of Astra 120's M_*(D) (D >= 263)
# ---------------------------------------------------------------------------

def run_suite_6():
    print("[Suite 6] Complete Exact Homotopy Audit of Astra 120's M_*(D) (D = 263, 300, 1000)...")
    J3 = [[F1, F1, F1], [F1, F1, F1], [F1, F1, F1]]

    # 1. Exact integer characteristic polynomial of K: det(lambda I - K) == (lambda + 1)(lambda^2 - 41 lambda + 30078)
    for lam in [Fraction(-2, 1), Fraction(-1, 1), F0, F1, F2, F3]:
        lamI_minus_K = [[(lam if i == j else F0) - K_ASTRA[i][j] for j in range(3)] for i in range(3)]
        det_val = mat_det(lamI_minus_K)
        expected = (lam + F1) * (lam * lam - Fraction(41, 1) * lam + Fraction(30078, 1))
        assert det_val == expected
    # Discriminant of quadratic factor is 41^2 - 4 * 30078 = -118631 < 0 => ZERO real negative poles for ALL D > 0, N >= 1!
    disc = 41 * 41 - 4 * 30078
    assert disc == -118631 < 0

    for D_int in [263, 300, 1000]:
        D = Fraction(D_int, 1)
        M3 = [[F1 - fdiv(K_ASTRA[i][j], D) for j in range(3)] for i in range(3)]
        # Verify M_*(D) passes 2-path pigeonhole P_{12} + P_{20} <= 1 for D >= 263
        P = mat_scale(M3, Fraction(1, 3))
        assert P[1][2] + P[2][0] <= F1
        # Atomless homotopy M_*(t) = (t/3) M_*(D) = t P:
        t_crit = fdiv(Fraction(9, 1) * D, F3 * D + F1)
        assert t_crit > Fraction(299, 100) and t_crit < F3
        # Check exact X(t), Y(t), sigma(t), C(t), B(t) at t = 2, t_crit, (t_crit + 3)/2, 3
        bd3 = exact_stationary_bundle(P, F3, M_override=M3)
        C3 = bd3["C"]
        assert bd3["sigma"] == fdiv(F3 * D, F3 * D + F1) < F1
        assert C3 > F1
        t_C = fdiv(F3, C3)
        assert t_C < t_crit < F3
        for t in [F1, F2, t_crit, fdiv(t_crit + F3, F2), F3]:
            Mt = mat_scale(M3, fdiv(t, F3))
            bdt = exact_stationary_bundle(P, t, M_override=Mt)
            assert all(v > 0 for v in bdt["x"]) and all(v > 0 for v in bdt["y"])
            assert bdt["sigma"] == fdiv(Fraction(9, 1) * D, t * (F3 * D + F1))
            assert bdt["C"] == fdiv(t, F3) * C3
            if t == F2:
                assert fdiv(F1, bdt["sigma"]) < Fraction(3, 4)  # v(2) < 3/4
                assert bdt["C"] < Fraction(3, 4)  # C(2) < 3/4
            if t > t_crit:
                Nt = mat_add(Mt, J3, F1, -F1)
                Bt = mat_inv(Nt)
                assert all(Bt[i][j] > 0 for i in range(3) for j in range(3))
                # Complete monotonicity first derivative B'(t) = -B(t) P B(t) < 0
                dBt = mat_scale(mat_mul(Bt, mat_mul(P, Bt)), -F1)
                assert all(dBt[i][j] < 0 for i in range(3) for j in range(3))
        # Exact Perron-Frobenius atomless law: 3 / (3 - t_crit) == T(3) + 1 == 3D + 1
        B3_atom = mat_inv(mat_add(M3, J3, F1, -F1))
        T3_atom = sum((B3_atom[i][j] for i in range(3) for j in range(3)), F0)
        assert T3_atom == F3 * D
        assert fdiv(F3, F3 - t_crit) == T3_atom + F1

        # Finite-N block model M_{*,N}(t) = (1/N) I + t (P - (1/(3N)) I), matching M_*(D) identically at t = 3!
        for N_int in [10, 100]:
            N = Fraction(N_int, 1)
            PN = [[P[i][j] - (Fraction(1, 3 * N_int) if i == j else F0) for j in range(3)] for i in range(3)]
            # At t=3: (1/N) I + 3 PN == M3 identically
            M3_N = [[(Fraction(1, N_int) if i == j else F0) + F3 * PN[i][j] for j in range(3)] for i in range(3)]
            assert M3_N == M3
            # Check strictly positive X(t), Y(t), increasing C(t) at t = 1, 2, 5/2, 29/10, 3
            prev_C = F0
            for t in [F1, F2, Fraction(5, 2), Fraction(29, 10), F3]:
                Mt_N = [[(Fraction(1, N_int) if i == j else F0) + t * PN[i][j] for j in range(3)] for i in range(3)]
                bdt = exact_stationary_bundle(PN, t, M_override=Mt_N)
                assert all(v > 0 for v in bdt["x"]) and all(v > 0 for v in bdt["y"])
                assert bdt["C"] > prev_C
                prev_C = bdt["C"]
                if t == F2:
                    assert bdt["C"] < Fraction(3, 4)
                    assert fdiv(F1, bdt["sigma"]) < Fraction(3, 4)
    print("  [PASS] Suite 6: Certified M_*(D) zero-pole discriminant (-118631), exact atomless & finite-N homotopy flows, and B(t) monotonicity.")


def main():
    print("=== Neon 171 Exact Zero-Float Verification Suite ===")
    run_suite_1()
    run_suite_2()
    run_suite_3()
    run_suite_4()
    run_suite_5()
    run_suite_6()
    print("=== ALL 6 SUITES PASSED WITH ZERO FLOATS AND 100% EXACT RATIONAL ARITHMETIC ===")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
