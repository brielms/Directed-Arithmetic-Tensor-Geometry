#!/usr/bin/env python3
"""
Neon 166 · Exact Zero-Float Verification Suite
Direction 1: Walk-Multiplicity (A^2, A^3), Nonnegative-Matrix / Conic Duality,
and the Stationary Quadratic Form C = m^T M m <= 1 for CH(3).

Pure Python standard library, exact rational (`fractions.Fraction`) arithmetic,
zero floating-point literals/calls, zero raw `/` operators.
"""

from fractions import Fraction
import sys

Q = Fraction


def fdiv(a: Fraction, b: Fraction) -> Fraction:
    """Exact rational division without raw `/` AST operator."""
    if b == 0:
        raise ZeroDivisionError("fdiv by zero")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def dec_str(q: Fraction, digits: int = 8) -> str:
    """Pure-integer fixed-point decimal formatter (zero floats, zero `/`)."""
    neg = q < 0
    a = -q if neg else q
    scale = 10 ** digits
    scaled = (a.numerator * scale + (a.denominator // 2)) // a.denominator
    ip, fp = divmod(scaled, scale)
    sign = "-" if neg else ""
    return f"{sign}{ip}.{fp:0{digits}d}"


def solve_linear(A: list[list[Fraction]], b: list[Fraction]) -> list[Fraction] | None:
    """Exact rational Gaussian elimination with full pivot check."""
    n = len(b)
    aug = [list(A[i]) + [b[i]] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if aug[r][col] != 0:
                piv = r
                break
        if piv is None:
            return None
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        inv_pv = fdiv(Q(1), pv)
        for j in range(col, n + 1):
            aug[col][j] = aug[col][j] * inv_pv
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                for j in range(col, n + 1):
                    aug[r][j] = aug[r][j] - fac * aug[col][j]
    sol = [aug[i][n] for i in range(n)]
    # Independent residual certification
    for i in range(n):
        lhs = sum(A[i][j] * sol[j] for j in range(n))
        assert lhs == b[i], f"Linear solve residual mismatch at row {i}"
    return sol


def invert_matrix(A: list[list[Fraction]]) -> list[list[Fraction]] | None:
    """Exact rational matrix inverse certified by A * inv = I and inv * A = I."""
    n = len(A)
    cols = []
    for c in range(n):
        rhs = [Q(1) if i == c else Q(0) for i in range(n)]
        col = solve_linear(A, rhs)
        if col is None:
            return None
        cols.append(col)
    inv = [[cols[j][i] for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(n):
            p1 = sum(A[i][k] * inv[k][j] for k in range(n))
            p2 = sum(inv[i][k] * A[k][j] for k in range(n))
            target = Q(1) if i == j else Q(0)
            assert p1 == target and p2 == target
    return inv


def mat_mul_int(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
    n = len(A)
    return [
        [sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)]
        for i in range(n)
    ]


def is_qfree3(A: list[list[int]]) -> bool:
    n = len(A)
    for i in range(n):
        if A[i][i] != 0:
            return False
        for j in range(n):
            if A[i][j] not in (0, 1):
                return False
            if A[i][j] and A[j][i]:
                return False
    A2 = mat_mul_int(A, A)
    for i in range(n):
        for j in range(n):
            if A2[i][j] > 0 and A[j][i] == 1:
                return False
    return True


def is_strong(A: list[list[int]]) -> bool:
    n = len(A)
    for reverse in (False, True):
        seen = {0}
        stack = [0]
        while stack:
            u = stack.pop()
            for v in range(n):
                has_edge = A[v][u] if reverse else A[u][v]
                if has_edge and v not in seen:
                    seen.add(v)
                    stack.append(v)
        if len(seen) != n:
            return False
    return True


def from_rows(rows: list[list[int]]) -> list[list[int]]:
    n = len(rows)
    A = [[0] * n for _ in range(n)]
    for i, nbrs in enumerate(rows):
        for j in nbrs:
            A[i][j] = 1
    return A


def circulant(n: int, shifts: list[int]) -> list[list[int]]:
    A = [[0] * n for _ in range(n)]
    for i in range(n):
        for s in shifts:
            A[i][(i + s) % n] = 1
    return A


def k_orbit_zm(m: int, S: list[list[list[int]]]) -> list[list[int]]:
    k = len(S)
    n = k * m
    A = [[0] * n for _ in range(n)]
    for bi in range(k):
        for bj in range(k):
            for x in range(m):
                u = bi * m + x
                for s in S[bi][bj]:
                    v = bj * m + ((x + s) % m)
                    A[u][v] = 1
    return A


def eval_digraph_exact(A: list[list[int]]) -> dict:
    """Full exact load x, stationary m of L=(I+3A)diag(x), C, U1, U2, E_{R,2}."""
    n = len(A)
    M = [[Q(1 if i == j else 3 * A[i][j]) for j in range(n)] for i in range(n)]
    x = solve_linear(M, [Q(1)] * n)
    assert x is not None and all(v > 0 for v in x), "Expected positive exact load x > 0"
    L = [[M[i][j] * x[j] for j in range(n)] for i in range(n)]
    # Verify row-stochasticity of L
    for i in range(n):
        assert sum(L[i]) == Q(1)
    # Solve L^T m = m, sum m = 1
    stat_sys = [
        [L[j][i] - (Q(1) if i == j else Q(0)) for j in range(n)]
        for i in range(n)
    ]
    stat_sys[-1] = [Q(1)] * n
    rhs = [Q(0)] * n
    rhs[-1] = Q(1)
    m = solve_linear(stat_sys, rhs)
    assert m is not None and all(v > 0 for v in m) and sum(m) == Q(1)
    # Verify all n stationary balance equations (including omitted last row!)
    for i in range(n):
        assert sum(L[j][i] * m[j] for j in range(n)) == m[i]
    h = [fdiv(m[i], x[i]) for i in range(n)]
    # Verify M^T m = h
    for i in range(n):
        assert sum(M[j][i] * m[j] for j in range(n)) == h[i]
    C = sum(m[i] * M[i][j] * m[j] for i in range(n) for j in range(n))
    assert C == sum(x[i] * h[i] * h[i] for i in range(n))
    sigma = sum(x)
    s = [sum(Q(A[i][j]) * x[j] for j in range(n)) for i in range(n)]
    t = [sum(Q(A[j][i]) * x[j] for j in range(n)) for i in range(n)]
    g = [t[i] - s[i] for i in range(n)]
    U1 = (sigma - Q(1)) - sum(m[i] * g[i] for i in range(n))
    ER2 = Q(0)
    for i in range(n):
        for j in range(i + 1, n):
            if A[i][j] == 0 and A[j][i] == 0:
                ER2 = ER2 + x[i] * x[j] * (h[i] - h[j]) * (h[i] - h[j])
    U2_nonedge = Q(1) - C + ER2
    U2_edge = C * (sigma - Q(1)) - sum(
        Q(A[i][j]) * x[i] * x[j] * (h[i] - h[j]) * (h[i] - h[j])
        for i in range(n)
        for j in range(n)
    )
    assert U2_nonedge == U2_edge
    return {
        "M": M, "x": x, "L": L, "m": m, "h": h,
        "C": C, "sigma": sigma, "s": s, "t": t, "g": g,
        "U1": U1, "U2": U2_nonedge, "ER2": ER2,
    }


def eval_quotient_exact(M: list[list[Fraction]], P: list[list[Fraction]] | None = None) -> dict | None:
    """Exact evaluation of k x k quotient load matrix M."""
    k = len(M)
    x = solve_linear(M, [Q(1)] * k)
    if x is None or any(v <= 0 for v in x):
        return None
    L = [[M[i][j] * x[j] for j in range(k)] for i in range(k)]
    stat_sys = [
        [L[j][i] - (Q(1) if i == j else Q(0)) for j in range(k)]
        for i in range(k)
    ]
    stat_sys[-1] = [Q(1)] * k
    rhs = [Q(0)] * k
    rhs[-1] = Q(1)
    m = solve_linear(stat_sys, rhs)
    if m is None or any(v <= 0 for v in m):
        return None
    for i in range(k):
        assert sum(L[j][i] * m[j] for j in range(k)) == m[i]
    h = [fdiv(m[i], x[i]) for i in range(k)]
    C = sum(m[i] * M[i][j] * m[j] for i in range(k) for j in range(k))
    sigma = sum(x)
    g = [fdiv(sum((M[j][i] - M[i][j]) * x[j] for j in range(k)), Q(3)) for i in range(k)]
    U1 = (sigma - Q(1)) - sum(m[i] * g[i] for i in range(k))
    res = {"x": x, "m": m, "h": h, "C": C, "sigma": sigma, "U1": U1}
    if P is not None:
        ER2 = Q(0)
        for i in range(k):
            for j in range(i + 1, k):
                r_ij = Q(1) - P[i][j] - P[j][i]
                ER2 = ER2 + r_ij * x[i] * x[j] * (h[i] - h[j]) * (h[i] - h[j])
        res["ER2"] = ER2
        res["U2"] = Q(1) - C + ER2
    return res


# ============================================================================
# SUITE 1: Double-Dense Z_4 / Z_{4t} Realizable Family, Exact Positive-Load
#          Rescue Bound 1 - C > (1/16)(1 - m_0)^2, & First-Order Tight Rigidity
# ============================================================================
def suite_1() -> None:
    print("=== Suite 1: Double-Dense Z_4 / Z_{4t} Family & Tight-Graph First-Order Rigidity ===")
    # 1a. Explicit 12-vertex strongly connected QFree(3) digraph D_12^dd on Z_4 x {0,1,2}
    S_dd = [
        [[1], [0], [0]],
        [[1, 2], [1], [0, 1]],
        [[1, 2], [1], [1]],
    ]
    A_dd = k_orbit_zm(4, S_dd)
    assert len(A_dd) == 12
    assert is_qfree3(A_dd) and is_strong(A_dd)
    # Check quotient matrix M(1, 1, 1) and full 12x12 uniform quadratic form
    M_111 = [
        [Q(1), Q(3, 4), Q(3, 4)],
        [Q(3, 2), Q(1), Q(3, 2)],
        [Q(3, 2), Q(3, 4), Q(1)],
    ]
    # M_sym has 1 on diag and 9/8 off-diag everywhere!
    for i in range(3):
        assert M_111[i][i] == Q(1)
        for j in range(3):
            if i != j:
                assert fdiv(M_111[i][j] + M_111[j][i], Q(2)) == Q(9, 8)
    # Uniform 12-vertex vector u = (1/12) * 1 gives u^T M_12 u = 13/12 > 1
    edges_dd = sum(A_dd[i][j] for i in range(12) for j in range(12))
    assert edges_dd == 48
    u12_quad = fdiv(Q(12 + 3 * edges_dd), Q(144))
    assert u12_quad == Q(13, 12) and u12_quad > Q(1)
    # Exact load M(1,1,1) X = 1 has negative coordinate!
    X_111 = solve_linear(M_111, [Q(1), Q(1), Q(1)])
    assert X_111 is not None and min(X_111) < Q(0)
    print(f"  D_12^dd (n=12, |E|=48): QFree(3)=True, strong=True, uniform m^T M m={u12_quad} > 1, exact X={[str(v) for v in X_111]} (not >0)")

    # 1b. Explicit 12-vertex positive-load realization D_12^+ (S11=S22=[], a0=1, a1=1/4, a2=1/4)
    S_pos = [
        [[1], [0], [0]],
        [[1, 2], [], [0, 1]],
        [[1, 2], [1], []],
    ]
    A_pos = k_orbit_zm(4, S_pos)
    assert len(A_pos) == 12 and is_qfree3(A_pos) and is_strong(A_pos)
    r_pos = eval_digraph_exact(A_pos)
    # Verify exact block loads X = (8/29, 20/29, 8/29), sigma = 36/29
    assert r_pos["x"][0] == Q(2, 29) and r_pos["x"][4] == Q(5, 29) and r_pos["x"][8] == Q(2, 29)
    assert r_pos["sigma"] == Q(36, 29)
    m0_blk = sum(r_pos["m"][0:4])
    assert m0_blk < Q(1, 2)
    assert Q(1) - r_pos["C"] > Q(1, 16) * (Q(1) - m0_blk) * (Q(1) - m0_blk)
    assert r_pos["C"] < Q(1) and r_pos["U1"] > Q(0) and r_pos["U2"] > Q(0)
    print(f"  D_12^+ (n=12, a=(1,1/4,1/4)): sigma={r_pos['sigma']}, C={r_pos['C']} ({dec_str(r_pos['C'])}), U1={dec_str(r_pos['U1'])}, U2={dec_str(r_pos['U2'])}")

    # 1c. Exact boundary limit M(1, 0, 0) of the Z_{4t} lift family: C = 745/784
    M_100 = [
        [Q(1), Q(3, 4), Q(3, 4)],
        [Q(3, 2), Q(0), Q(3, 2)],
        [Q(3, 2), Q(3, 4), Q(0)],
    ]
    r_100 = eval_quotient_exact(M_100)
    assert r_100 is not None
    assert r_100["x"] == [Q(2, 5), Q(8, 15), Q(4, 15)]
    assert r_100["sigma"] == Q(6, 5)
    assert r_100["m"] == [Q(1, 2), Q(2, 7), Q(3, 14)]
    assert r_100["C"] == Q(745, 784)
    print(f"  Z_{{4t}} boundary M(1,0,0): X={[str(v) for v in r_100['x']]}, m={[str(v) for v in r_100['m']]}, C={r_100['C']} ({dec_str(r_100['C'])})")

    # 1d. Certify positive-load equivalence & 6-line bound 1 - C > (1/16)(1 - m_0)^2 across 125 rational grid points
    #     PLUS explicit Z_{12} (t=3, n=36) lift check confirming coset-lift QFree(3) realization!
    a0_vals = [Q(1, 5), Q(2, 5), Q(3, 5), Q(4, 5), Q(1)]
    a12_vals = [Q(1, 20), Q(1, 4), Q(1, 2), Q(2, 3), Q(74, 100)]
    checked = 0
    for a0 in a0_vals:
        for a1 in a12_vals:
            for a2 in a12_vals:
                M_cur = [
                    [a0, Q(3, 4), Q(3, 4)],
                    [Q(3, 2), a1, Q(3, 2)],
                    [Q(3, 2), Q(3, 4), a2],
                ]
                rc = eval_quotient_exact(M_cur)
                assert rc is not None
                m0 = rc["m"][0]
                assert m0 < Q(1, 2)
                assert Q(1) - rc["C"] > Q(1, 16) * (Q(1) - m0) * (Q(1) - m0)
                checked += 1
    # Verify boundary failure at a1 = 3/4 or a2 = 3/4
    for bad in [(Q(1), Q(3, 4), Q(1, 2)), (Q(1), Q(1, 2), Q(3, 4)), (Q(1, 2), Q(4, 5), Q(1, 4))]:
        M_bad = [[bad[0], Q(3, 4), Q(3, 4)], [Q(3, 2), bad[1], Q(3, 2)], [Q(3, 2), Q(3, 4), bad[2]]]
        assert eval_quotient_exact(M_bad) is None
    # Explicit Z_{12} (t=3, n=36) coset lift with S_00 = {1,5,9} U {4} (a0=13/12? No, 1+3*3=10, 10/12; wait: t=4 gives Z_{16},
    # where H=4*Z_{16}~=Z_4 has QFree(3) subset {4}, giving S_{00}={1,5,9,13,4} size 5 => alpha_0=(1+15)/16=1!)
    # Check Z_{16} coset lift (n=48): S_{00}={1,5,9,13,4} (a0=1), S_{11}={1,5,9} (a1=10/16=5/8<3/4), S_{22}={1,5,9} (a2=5/8<3/4)!
    c0 = [0, 4, 8, 12]
    c1 = [1, 5, 9, 13]
    c2 = [2, 6, 10, 14]
    S_z16 = [
        [c1 + [4], c0, c0],
        [c1 + c2, [1, 5, 9], c0 + c1],
        [c1 + c2, c1, [1, 5, 9]],
    ]
    A_48 = k_orbit_zm(16, S_z16)
    assert len(A_48) == 48 and is_qfree3(A_48) and is_strong(A_48)
    M_48_q = [
        [Q(1), Q(3, 4), Q(3, 4)],
        [Q(3, 2), Q(5, 8), Q(3, 2)],
        [Q(3, 2), Q(3, 4), Q(5, 8)],
    ]
    r48 = eval_quotient_exact(M_48_q)
    assert r48 is not None and r48["C"] < Q(1)
    assert Q(1) - r48["C"] > Q(1, 16) * (Q(1) - r48["m"][0]) * (Q(1) - r48["m"][0])
    print(f"  Verified {checked} positive-load grid points + 48-vertex Z_16 lift (a=(1,5/8,5/8), C={dec_str(r48['C'])} < 1)")

    # 1e. Exact first-order rigidity at tight graphs (C = 1, sigma = 1 => (M + M^T) m_0 = 2 * 1)
    c4 = circulant(4, [1])
    # C_4[C_4, 1, 1, 1] (n = 7 non-regular tight!)
    c4_c4 = from_rows([
        [1, 4], [2, 4], [3, 4], [0, 4], [5], [6], [0, 1, 2, 3],
    ])
    for name, A in [("I(7,2)", circulant(7, [1, 2])), ("I(10,3)", circulant(10, [1, 2, 3])), ("C4[C4,1^3]", c4_c4)]:
        assert is_qfree3(A) and is_strong(A)
        r = eval_digraph_exact(A)
        assert r["sigma"] == Q(1) and r["C"] == Q(1) and r["m"] == r["x"]
        n = len(A)
        M = r["M"]
        for i in range(n):
            val = sum((M[i][j] + M[j][i]) * r["m"][j] for j in range(n))
            assert val == Q(2), f"(M+M^T)m_0 != 2 on tight {name}"
        # Check exact finite-difference slope at eps = 1/10000 for perturbing M[0,0] -> 1 - eps
        eps = Q(1, 10000)
        M_pert = [[M[i][j] for j in range(n)] for i in range(n)]
        M_pert[0][0] = M_pert[0][0] - eps
        rp = eval_quotient_exact(M_pert)
        assert rp is not None and rp["C"] < Q(1)
        slope = fdiv(rp["C"] - Q(1), eps)
        expected = -r["m"][0] * r["m"][0]
        # Slope matches -m_0^2 to O(eps)
        assert abs(slope - expected) < Q(1, 1000)
    print("  Verified exact first-order rigidity (M + M^T) m_0 = 2*1 and dC/d(-lam_0) = -m_0^2 on I(7,2), I(10,3), C4[C4,1^3].")


# ============================================================================
# SUITE 2: Exact All-N Weighted 2-Walk Flux Conservation, Shortcut-vs-Nonedge
#          Formula for 1 - C, and P_A = L - D_x Trace/Power Tower
# ============================================================================
def suite_2() -> None:
    print("=== Suite 2: Exact Weighted 2-Walk Conservation & Shortcut-vs-Nonedge 1 - C ===")
    k33m = from_rows([[4, 5], [3, 5], [3, 4], [0], [1], [2]])
    c4_c4 = from_rows([[1, 4], [2, 4], [3, 4], [0, 4], [5], [6], [0, 1, 2, 3]])
    g7_asym = from_rows([[3, 5], [4, 6], [1, 3, 4], [1, 6], [0], [2], [4, 5]])
    g8_low = from_rows([[3, 4, 7], [2, 5], [6], [2, 4], [1, 2], [0, 3], [0, 5, 7], [1, 3, 4]])
    g8_diff = from_rows([[2, 4], [3, 6], [1, 5], [0, 6], [1, 2], [7], [0, 5], [0, 1, 3, 4]])
    d12_pos = k_orbit_zm(4, [[[1], [0], [0]], [[1, 2], [], [0, 1]], [[1, 2], [1], []]])

    bank = [
        ("C4", circulant(4, [1])),
        ("C5", circulant(5, [1])),
        ("K_{3,3}-M", k33m),
        ("I(7,2)", circulant(7, [1, 2])),
        ("I(10,3)", circulant(10, [1, 2, 3])),
        ("C4[C4,1^3]", c4_c4),
        ("G7_asym", g7_asym),
        ("G8_low", g8_low),
        ("G8_diff", g8_diff),
        ("D12_pos", d12_pos),
    ]
    for name, A in bank:
        assert is_qfree3(A) and is_strong(A)
        n = len(A)
        r = eval_digraph_exact(A)
        x, m, s, C = r["x"], r["m"], r["s"], r["C"]
        # Build W2 = A diag(x) A
        W2 = [[sum(Q(A[i][u]) * x[u] * Q(A[u][j]) for u in range(n)) for j in range(n)] for i in range(n)]
        # 1. Exact Hadamard partition: W2 o (I + A^T) = 0
        for i in range(n):
            assert W2[i][i] == Q(0)
            for j in range(n):
                if A[j][i] == 1:
                    assert W2[i][j] == Q(0)
        # 2. Disjointness and zero-arc separation of O_i cap I_j and O_j cap I_i on every non-edge {i, j}
        for i in range(n):
            for j in range(i + 1, n):
                if A[i][j] == 0 and A[j][i] == 0:
                    Aij = [u for u in range(n) if A[i][u] == 1 and A[u][j] == 1]
                    Aji = [v for v in range(n) if A[j][v] == 1 and A[v][i] == 1]
                    assert set(Aij).isdisjoint(set(Aji))
                    for u in Aij:
                        for v in Aji:
                            assert A[u][v] == 0 and A[v][u] == 0
        # 3. Exact 2-walk flux conservation identity:
        #    sum_{i->j} m_i m_j (s_i - W2_ij) == sum_{{i,j} nonedge} m_i m_j (W2_ij + W2_ji)
        lhs_flux = sum(m[i] * m[j] * (s[i] - W2[i][j]) for i in range(n) for j in range(n) if A[i][j] == 1)
        rhs_flux = sum(
            m[i] * m[j] * (W2[i][j] + W2[j][i])
            for i in range(n)
            for j in range(i + 1, n)
            if A[i][j] == 0 and A[j][i] == 0
        )
        assert lhs_flux == rhs_flux
        # 4. Exact 1 - C walk-multiplicity formula:
        nonedge_pos = sum(
            m[i] * m[j] * (x[i] + x[j] + Q(3) * (s[i] - W2[i][j]) + Q(3) * (s[j] - W2[j][i]))
            for i in range(n)
            for j in range(i + 1, n)
            if A[i][j] == 0 and A[j][i] == 0
        )
        arc_sc = sum(
            m[i] * m[j] * (x[i] + Q(3) * W2[i][j])
            for i in range(n)
            for j in range(n)
            if A[i][j] == 1
        )
        assert nonedge_pos - arc_sc == Q(1) - C
        # 5. Sub-stochastic walk operator P_A = 3 A diag(x) = L - D_x trace vanishing & 9 m^T W2 m identity
        PA = [[Q(3 * A[i][j]) * x[j] for j in range(n)] for i in range(n)]
        for i in range(n):
            for j in range(n):
                assert PA[i][j] == r["L"][i][j] - (x[i] if i == j else Q(0))
        PA2 = [[sum(PA[i][k] * PA[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
        PA3 = [[sum(PA2[i][k] * PA[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
        assert sum(PA[i][i] for i in range(n)) == Q(0)
        assert sum(PA2[i][i] for i in range(n)) == Q(0)
        assert sum(PA3[i][i] for i in range(n)) == Q(0)
        mW2m = sum(m[i] * W2[i][j] * m[j] for i in range(n) for j in range(n))
        mAm = sum(m[i] * Q(A[i][j]) * m[j] for i in range(n) for j in range(n))
        assert Q(9) * mW2m == Q(3) * mAm - Q(3) * sum(x[i] * m[i] * m[j] for i in range(n) for j in range(n) if A[i][j] == 1)
    print(f"  Verified ALL 5 exact walk-multiplicity identities + zero-arc mediator separation across {len(bank)} diverse QFree(3) digraphs.")


# ============================================================================
# SUITE 3: Unconditional 3-Block Biregular Directed-Bridge WeightedCH(3)
#          (Zero Density Threshold!) — Algebraic Certificates & Block Averaging
# ============================================================================
def suite_3() -> None:
    print("=== Suite 3: Complete 3-Block Directed-Bridge WeightedCH(3) (Zero Density Threshold) ===")
    # 3a. Exact polynomial certificates for Theorem 2.2 (Subcase 2b-ii):
    #     P'(r) = (2+r)(1+2r)/9, q(z) = (r+z)^2 - 4 P'(r) z.
    #     Verify endpoints on r in [-1/4, 1/10]:
    #     (1) At z = 1/4: 144 * q(1/4) = 112 r^2 - 8 r - 23 (convex quadratic)
    def poly_144_q_quarter(r: Fraction) -> Fraction:
        return Q(112) * r * r - Q(8) * r - Q(23)
    assert poly_144_q_quarter(Q(-1, 4)) == Q(-14) and poly_144_q_quarter(Q(1, 10)) == Q(-567, 25)
    # Check algebraic identity 144 * ((r + 1/4)^2 - (2+r)(1+2r)/9) == 112 r^2 - 8 r - 23 at 5 points (degree 2 => identical!)
    for r in [Q(-1, 4), Q(-1, 8), Q(0), Q(1, 20), Q(1, 10)]:
        P_prime = fdiv((Q(2) + r) * (Q(1) + Q(2) * r), Q(9))
        q_quarter = (r + Q(1, 4)) * (r + Q(1, 4)) - P_prime
        assert Q(144) * q_quarter == poly_144_q_quarter(r)
        assert q_quarter < Q(0)
        # (2) At z = P'(r): q(P') = (r - P')(r + 3 P'), where P' - r = 2(1-r)^2/9 > 0 and r + 3 P' = (2(r+2)^2 - 6)/3 > 0!
        assert P_prime - r == fdiv(Q(2) * (Q(1) - r) * (Q(1) - r), Q(9)) and P_prime > r
        assert r + Q(3) * P_prime == fdiv(Q(2) * (r + Q(2)) * (r + Q(2)) - Q(6), Q(3))
        assert r + Q(3) * P_prime >= Q(1, 24)
        q_left = (r + P_prime) * (r + P_prime) - Q(4) * P_prime * P_prime
        assert q_left == (r - P_prime) * (r + Q(3) * P_prime) and q_left < Q(0)
    # Verify upper bound r < 1/10 from P'(r) < 1/4: at r = 1/10, P'(1/10) = (21/10)*(12/10)/9 = 252/900 = 7/25 > 1/4!
    P_at_tenth = fdiv((Q(2) + Q(1, 10)) * (Q(1) + Q(2, 10)), Q(9))
    assert P_at_tenth == Q(7, 25) and P_at_tenth > Q(1, 4)

    # 3b. Sweep exact rational directed-bridge quotient tuples across ALL regimes (including f > a, a >= f, b <= 1/3, b > 1/3)
    #     requiring ONLY s0, s1, s2 >= 0, a, b, c > 0, f >= 0, b + c <= 1, and 2-block SNC s0*s1 >= u_+*v_+!
    checked_pos = 0
    min_sig_seen = Q(100)
    grid_p = [Q(1, 6), Q(1, 3), Q(2, 5), Q(1, 2), Q(3, 5), Q(2, 3)]
    grid_s = [Q(0), Q(1, 10), Q(1, 3), Q(3, 4)]
    for a in [Q(1, 5), Q(3, 8), Q(1, 2), Q(3, 5)]:
        for b in [Q(1, 5), Q(1, 3), Q(1, 2), Q(3, 5)]:
            for c in [Q(1, 5), Q(2, 5), Q(1, 2)]:
                if b + c > Q(1):
                    continue
                for f in [Q(0), Q(1, 4), Q(2, 5), Q(1, 2), Q(3, 5)]:
                    u01 = Q(2) * a + f - Q(1)
                    v01 = a + Q(2) * f - Q(1)
                    req = (u01 * v01) if (u01 > 0 and v01 > 0) else Q(0)
                    for s0 in grid_s:
                        for s1 in grid_s:
                            if s0 * s1 < req:
                                continue
                            for s2 in [Q(0), Q(1, 2)]:
                                M = [
                                    [Q(1) - s0, Q(3) * a, Q(0)],
                                    [Q(3) * f, Q(1) - s1, Q(3) * b],
                                    [Q(3) * c, Q(0), Q(1) - s2],
                                ]
                                r = eval_quotient_exact(M)
                                if r is not None:
                                    assert r["sigma"] > Q(1), f"Violated sigma > 1 at {(a,b,c,f,s0,s1,s2)}"
                                    checked_pos += 1
                                    if r["sigma"] < min_sig_seen:
                                        min_sig_seen = r["sigma"]

    # 3c. Explicit finite 3-block biregular directed-bridge QFree(3) digraph (n=21 on Z_7 x {0,1,2})
    #     with internally regular blocks verifying exact block-averaging identity for an arbitrary NON-UNIFORM weight w >= 0!
    # On Z_7: S00={1}, S11={1}, S22={1,2} (regular!), S01={0,1}, S10={1}, S12={0,1}, S20={1,2}, S02=S21=[]!
    # Check QFree(3):
    #   0->1->2->0: {0,1}+{0,1}+{1,2} = {1,2,3,4} (no 0 mod 7!)
    #   0->1->0: {0,1}+{1} = {1,2} (no 0!)
    #   0->0->1->0: {1}+{1,2} = {2,3} (no 0!)
    #   1->1->0->1: {1}+{1,2} = {2,3} (no 0!)
    S_br21 = [
        [[1], [0, 1], []],
        [[1], [1], [0, 1]],
        [[1, 2], [], [1, 2]],
    ]
    A_br21 = k_orbit_zm(7, S_br21)
    assert len(A_br21) == 21 and is_qfree3(A_br21) and is_strong(A_br21)
    # Arbitrary non-uniform weight vector w on 21 vertices
    w_arb = [Q((i * i + 3 * i + 1) % 11) for i in range(21)]
    W_blk = [sum(w_arb[0:7]), sum(w_arb[7:14]), sum(w_arb[14:21])]
    M_br21 = [
        [Q(4, 7), Q(6, 7), Q(0)],
        [Q(3, 7), Q(4, 7), Q(6, 7)],
        [Q(6, 7), Q(0), Q(1)],
    ]
    for blk in range(3):
        avg_load = fdiv(
            sum(w_arb[v] + Q(3) * sum(Q(A_br21[v][u]) * w_arb[u] for u in range(21)) for v in range(7 * blk, 7 * blk + 7)),
            Q(7),
        )
        quot_load = sum(M_br21[blk][j] * W_blk[j] for j in range(3))
        assert avg_load == quot_load
    # And confirm weighted CH(3) holds on w_arb (at least one vertex has load <= sum(w_arb))
    tot_w = sum(w_arb)
    assert any(w_arb[v] + Q(3) * sum(Q(A_br21[v][u]) * w_arb[u] for u in range(21)) <= tot_w for v in range(21))
    print(f"  Exact polynomials certified; {checked_pos} positive-load bridge tuples all satisfy sigma > 1 (min={dec_str(min_sig_seen)}); 21v block-averaging exact.")


# ============================================================================
# SUITE 4: Below-2/5 Algebraic C > 1 Bridge Witnesses, Extended Overlap-Rigidity
#          Exclusion, & Exact Astra 120 M_*(D) Walk-Multiplicity Threshold
# ============================================================================
def cert_3x3_snc(M: list[list[Fraction]], mu1: list[Fraction], mu2: list[Fraction]) -> None:
    """Certify 1D, 2D, and 3D weighted SNC in both directions via explicit Farkas vectors mu >= 0."""
    H1 = [[Q(1) - fdiv(Q(2) * M[i][j] + M[j][i], Q(3)) for j in range(3)] for i in range(3)]
    H2 = [[Q(1) - fdiv(Q(2) * M[j][i] + M[i][j], Q(3)) for j in range(3)] for i in range(3)]
    for H, mu in [(H1, mu1), (H2, mu2)]:
        # 1D
        for i in range(3):
            assert H[i][i] >= Q(0)
        # 2D
        for i in range(3):
            for j in range(i + 1, 3):
                a, b = H[i][i], H[j][j]
                u, v = -H[i][j], -H[j][i]
                if u > 0 and v > 0:
                    assert a * b >= u * v
        # 3D Farkas certificate: mu >= 0, sum(mu) > 0, and H^T mu >= 0 (hence mu^T H w >= 0 for all w >= 0!)
        assert all(v >= 0 for v in mu) and sum(mu) > 0
        for j in range(3):
            col_val = sum(mu[i] * H[i][j] for i in range(3))
            assert col_val >= Q(0), f"3D SNC Farkas failed at col {j}: {col_val}"


def suite_4() -> None:
    print("=== Suite 4: Below-2/5 C > 1 Bridge Witnesses, Extended Overlap-Rigidity, & Astra 120 M_*(D) ===")
    # 4a. Three exact algebraic C > 1 bridge quotients at/below min(a,b,c) <= 2/5 passing L1+L2+L3+full 2D/3D SNC!
    witnesses = [
        ("Bridge(2/5, 3/5, 2/5, 3/10)", Q(2, 5), Q(3, 5), Q(2, 5), Q(3, 10), Q(63882, 63845), Q(335, 324)),
        ("Bridge(3/8, 5/8, 3/8, 5/16)", Q(3, 8), Q(5, 8), Q(3, 8), Q(5, 16), Q(8845929, 8844676), Q(1244, 1215)),
        ("Bridge(11/30, 19/30, 11/30, 19/60)", Q(11, 30), Q(19, 30), Q(11, 30), Q(19, 60), Q(4041279, 4041005), Q(2345, 2299)),
    ]
    for label, a, b, c, f, exp_C, exp_sig in witnesses:
        # Check L1, L2, L3
        assert a + f <= Q(1) and a + b <= Q(1) and b + c <= Q(1) and c + a <= Q(1)
        assert Q(1) <= Q(3) - Q(3) * a - fdiv(Q(3) * f, Q(2))
        assert Q(1) <= Q(3) - Q(3) * f - fdiv(Q(3) * a, Q(2))
        assert Q(1) <= Q(3) - Q(3) * b and Q(1) <= Q(3) - Q(3) * c
        assert min(a, b, c) <= Q(2, 5)
        P = [[Q(0), a, Q(0)], [f, Q(0), b], [c, Q(0), Q(0)]]
        M = [[Q(1), Q(3) * a, Q(0)], [Q(3) * f, Q(1), Q(3) * b], [Q(3) * c, Q(0), Q(0)]]
        # On all three: H1 has row 2 = (1 - 2c, 1 - b, 1) >= 0 (wait: 1-2c > 0 since c <= 2/5!) -> mu1 = (0,0,1) certifies H1^T mu1 >= 0!
        # Wait: check H2! In H2, row 0 = (0, 1-a-2f, 1-c) = (0, 0, 1-c) >= 0 -> mu2 = (1,0,0) certifies H2^T mu2 >= 0!
        cert_3x3_snc(M, [Q(0), Q(0), Q(1)], [Q(1), Q(0), Q(0)])
        r = eval_quotient_exact(M, P)
        assert r is not None
        assert r["C"] == exp_C and r["C"] > Q(1)
        assert r["sigma"] == exp_sig and r["sigma"] > Q(1)
        assert r["U1"] > Q(0) and r["U2"] > Q(0)
        # Verify ALL 6 Extended Overlap-Rigidity conditions hold AND b > 1/2 violates the forced ceiling b <= 1/2!
        assert Q(2) * c + b > Q(1)
        assert Q(2) * a + b > Q(1)
        assert Q(3) * a + Q(2) * b > Q(2)
        assert b > (Q(1) - a) * (Q(1) - a)
        assert a + c + max(a, c) > Q(1)
        assert Q(2) * a + f > Q(1)
        assert b > Q(1, 2)
        print(f"  {label}: min(a,b,c)={min(a,b,c)} <= 2/5, C={r['C']} ({dec_str(r['C'])}) > 1, U1={dec_str(r['U1'])}>0, KILLED by ExtOverlap (b={b}>1/2)")

    # 4b. Astra 120 §3.3 M_*(D) = J - K/D across exact pigeonhole cutoff D = 262 vs D = 263
    K = [
        [Q(12), Q(-66), Q(53)],
        [Q(135), Q(12), Q(-148)],
        [Q(-115), Q(98), Q(16)],
    ]
    for D in [256, 262, 263, 264, 300, 1000]:
        M = [[Q(1) - fdiv(K[i][j], Q(D)) for j in range(3)] for i in range(3)]
        P = [[Q(0) if i == j else fdiv(M[i][j], Q(3)) for j in range(3)] for i in range(3)]
        # Exact 2-path / 3-cycle pigeonhole sum P[1][2] + P[2][0]
        p_sum = P[1][2] + P[2][0]
        assert p_sum == Q(2, 3) + fdiv(Q(263), Q(3 * D))
        if D <= 262:
            assert p_sum > Q(1)
        else:
            assert p_sum <= Q(1)
            # Check ALL 6 triple pigeonholes and L3 internal cut bounds
            for i in range(3):
                for j in range(3):
                    if i == j:
                        continue
                    assert P[i][j] + P[j][i] <= Q(1)
                    assert M[i][i] <= Q(3) - Q(3) * P[i][j] - fdiv(Q(3) * P[j][i], Q(2))
                    assert M[i][i] <= Q(3) - Q(3) * P[j][i] - fdiv(Q(3) * P[i][j], Q(2))
                    for rr in range(3):
                        if rr != i and rr != j:
                            assert P[j][rr] + P[rr][i] <= Q(1)
            # Certify full 1D/2D/3D weighted SNC in both directions!
            # Recall H1 = E/D where col 1 of E is >0 and (5,0,1) E = (1, 21, 1) > 0 => mu1 = (5, 0, 1) certifies H1!
            # For H2 = E^T / D? Wait: H1 = J - (2M+M^T)/3 = (2K+K^T)/(3D) = E/D;
            # H2 = J - (2M^T+M)/3 = (2K^T+K)/(3D) = E^T/D, so mu2 = (0, 1, 0) gives (E^T)^T mu2 = E mu2 = col 1 of E = (1, 12, 16) > 0!
            cert_3x3_snc(M, [Q(5), Q(0), Q(1)], [Q(0), Q(1), Q(0)])
        r = eval_quotient_exact(M, P)
        assert r is not None
        assert r["sigma"] == fdiv(Q(3 * D), Q(3 * D + 1)) and r["sigma"] < Q(1)
        assert r["C"] > Q(1) and r["U1"] < Q(0) and r["U2"] < Q(0)
        # Also verify B = (M - J)^{-1} = -D K^{-1} > 0 entrywise!
        N = [[M[i][j] - Q(1) for j in range(3)] for i in range(3)]
        B = invert_matrix(N)
        assert B is not None and all(B[i][j] > Q(0) for i in range(3) for j in range(3))
        status = "KILLED by 2-path pigeonhole" if D <= 262 else "SURVIVES ALL L1-L4 + 2-walk linear bounds"
        print(f"  Astra120 M_*({D:4d}): P12+P20={dec_str(p_sum, 6)}, sig={r['sigma']}, C={dec_str(r['C'], 6)}, U1={dec_str(r['U1'], 6)} -> {status}")


# ============================================================================
# SUITE 5: Complete 4-Rung Conic-Copositivity Refutation Ladder for Q_sym
# ============================================================================
def suite_5() -> None:
    print("=== Suite 5: 4-Rung Conic-Copositivity Refutation Ladder for Q_sym ===")
    # Rung 1: Simplex Delta_n on I(7, 2)
    A7 = circulant(7, [1, 2])
    M7 = [[Q(1 if i == j else 3 * A7[i][j]) for j in range(7)] for i in range(7)]
    mu_tri = [Q(1, 3), Q(1, 3), Q(1, 3), Q(0), Q(0), Q(0), Q(0)]
    q_tri = sum(mu_tri[i] * M7[i][j] * mu_tri[j] for i in range(7) for j in range(7))
    assert q_tri == Q(4, 3) and q_tri > Q(1)
    print(f"  Rung 1 (Simplex on I(7,2)): mu_T3^T M mu_T3 = {q_tri} > 1")

    # Rung 2: Circulation / All-Markov-Stationary cone K_circ on I(3d+1, d) for d = 2..8
    for d in range(2, 9):
        n = 3 * d + 1
        Ad = circulant(n, list(range(1, d + 1)))
        assert is_qfree3(Ad) and is_strong(Ad)
        cyc = list(range(d + 1)) + [2 * d, 3 * d]
        k = len(cyc)
        assert k == d + 3
        # Verify cyc is a genuine directed cycle in Ad!
        for idx in range(k):
            assert Ad[cyc[idx]][cyc[(idx + 1) % k]] == 1
        # Count arcs of Ad induced on cyc
        arc_cnt = sum(Ad[u][v] for u in cyc for v in cyc)
        assert arc_cnt == (d * d + 3 * d + 4) // 2
        quad_c = fdiv(Q(k + 3 * arc_cnt), Q(k * k))
        expected_c = fdiv(Q(3 * d * d + 11 * d + 18), Q(2 * (d + 3) * (d + 3)))
        assert quad_c == expected_c and quad_c > Q(1)
        if d in (2, 3, 8):
            print(f"  Rung 2 (K_circ on I({n},{d}), {k}-cycle): arcs={arc_cnt}, mu_C^T M mu_C = {quad_c} ({dec_str(quad_c)}) > 1")

    # Rung 3a: Unweighted simple random walk (w = 1) dual measure on 5-vertex strong QFree(3) D_5 = I(7,2)[{0,1,2,4,6}]
    D5 = from_rows([[1, 2], [2], [3], [4], [0, 1]])
    assert is_qfree3(D5) and is_strong(D5)
    d5_out = [sum(D5[i]) for i in range(5)]
    P5 = [[fdiv(Q(D5[i][j]), Q(d5_out[i])) for j in range(5)] for i in range(5)]
    sys5 = [[P5[j][i] - (Q(1) if i == j else Q(0)) for j in range(5)] for i in range(5)]
    sys5[-1] = [Q(1)] * 5
    pi5 = solve_linear(sys5, [Q(0), Q(0), Q(0), Q(0), Q(1)])
    assert pi5 is not None and all(v > 0 for v in pi5)
    nu5 = [fdiv(pi5[i], Q(d5_out[i])) for i in range(5)]
    tot5 = sum(nu5)
    m5 = [fdiv(v, tot5) for v in nu5]
    assert m5 == [Q(1, 14), Q(3, 14), Q(4, 14), Q(4, 14), Q(2, 14)]
    M5 = [[Q(1 if i == j else 3 * D5[i][j]) for j in range(5)] for i in range(5)]
    C5_unif = sum(m5[i] * M5[i][j] * m5[j] for i in range(5) for j in range(5))
    assert C5_unif == Q(199, 196) and C5_unif > Q(1)
    print(f"  Rung 3a (Simple-walk dual on 5v D_5): m={ [str(v) for v in m5] }, m^T M m = {C5_unif} ({dec_str(C5_unif)}) > 1")

    # Rung 3b: Positive non-exact weight w = (10,10,10,1,10,1,10) on tight SBA I(7, 2)
    w7 = [Q(10), Q(10), Q(10), Q(1), Q(10), Q(1), Q(10)]
    s7 = [sum(Q(A7[i][j]) * w7[j] for j in range(7)) for i in range(7)]
    P7w = [[fdiv(Q(A7[i][j]) * w7[j], s7[i]) for j in range(7)] for i in range(7)]
    sys7 = [[P7w[j][i] - (Q(1) if i == j else Q(0)) for j in range(7)] for i in range(7)]
    sys7[-1] = [Q(1)] * 7
    pi7w = solve_linear(sys7, [Q(0)] * 6 + [Q(1)])
    assert pi7w is not None and all(v > 0 for v in pi7w)
    nu7w = [fdiv(pi7w[i], s7[i]) for i in range(7)]
    tot7w = sum(nu7w)
    m7w = [fdiv(v, tot7w) for v in nu7w]
    C7w = sum(m7w[i] * M7[i][j] * m7w[j] for i in range(7) for j in range(7))
    assert C7w == Q(155960432647, 153451609441) and C7w > Q(1)
    print(f"  Rung 3b (Non-exact w>0 dual on SBA I(7,2)): m^(w)^T M m^(w) = {C7w} ({dec_str(C7w)}) > 1")
    print("  Rung 4 (Full interior anti-copositivity without x>0): D_12^dd certified in Suite 1 (13/12 > 1).")


# ============================================================================
# SUITE 6: Signed-Inverse Walk-Multiplicity Matrix/Trace Laws, Primal-Dual
#          Stationary Reciprocity C_x, Farkas Dual, & Schur-Complement Negativity
# ============================================================================
def suite_6() -> None:
    print("=== Suite 6: Signed-Inverse Walk Laws, Primal-Dual Reciprocity, & Conic Duals ===")
    k33m = from_rows([[4, 5], [3, 5], [3, 4], [0], [1], [2]])
    g7_asym = from_rows([[3, 5], [4, 6], [1, 3, 4], [1, 6], [0], [2], [4, 5]])
    g8_diff = from_rows([[2, 4], [3, 6], [1, 5], [0, 6], [1, 2], [7], [0, 5], [0, 1, 3, 4]])
    d12_pos = k_orbit_zm(4, [[[1], [0], [0]], [[1, 2], [], [0, 1]], [[1, 2], [1], []]])
    # Prime-order cyclotomic SBA G_29 = Cay(F_29, <7>) (Neon 36 Rung 3: all fwd/rev B > 0, diag < 0)
    H29 = sorted({pow(7, k, 29) for k in range(7)})
    assert len(H29) == 7
    g29 = circulant(29, H29)
    assert is_qfree3(g29) and is_strong(g29)

    inv_bank = [
        ("C5", circulant(5, [1]), True),
        ("K_{3,3}-M", k33m, True),
        ("G7_asym", g7_asym, True),
        ("G8_diff", g8_diff, True),
        ("D12_pos", d12_pos, False),
        ("G29_cyclo", g29, True),
    ]
    for name, A, two_pos_laws in inv_bank:
        n = len(A)
        N = [[Q(1 if i == j else 3 * A[i][j]) - Q(1) for j in range(n)] for i in range(n)]
        B = invert_matrix(N)
        assert B is not None
        u = [sum(B[i][j] for j in range(n)) for i in range(n)]
        v = [sum(B[i][j] for i in range(n)) for j in range(n)]
        T = sum(u)
        trB = sum(B[i][i] for i in range(n))
        d_out = [sum(A[i]) for i in range(n)]
        d_in = [sum(A[i][j] for i in range(n)) for j in range(n)]
        E_cnt = sum(d_out)
        A2 = mat_mul_int(A, A)
        A3 = mat_mul_int(A2, A)
        # 1. Exact matrix laws: 9 A^2 B = B - I + 3A + (3 d^+ - 1) v^T and 9 B A^2 = B - I + 3A + u (3 d^- - 1)^T
        for i in range(n):
            for j in range(n):
                lhs1 = Q(9) * sum(Q(A2[i][k]) * B[k][j] for k in range(n))
                rhs1 = B[i][j] - (Q(1) if i == j else Q(0)) + Q(3 * A[i][j]) + Q(3 * d_out[i] - 1) * v[j]
                assert lhs1 == rhs1
                lhs2 = Q(9) * sum(B[i][k] * Q(A2[k][j]) for k in range(n))
                rhs2 = B[i][j] - (Q(1) if i == j else Q(0)) + Q(3 * A[i][j]) + u[i] * Q(3 * d_in[j] - 1)
                assert lhs2 == rhs2
        # 2. Exact Hadamard trace laws for A^2 B and A^3 B
        tr_A2B_sc = sum(Q(A2[i][j]) * B[j][i] for i in range(n) for j in range(n) if A[i][j] == 1)
        tr_A2B_R = sum(
            Q(A2[i][j]) * B[j][i]
            for i in range(n)
            for j in range(n)
            if i != j and A[i][j] == 0 and A[j][i] == 0
        )
        assert Q(9) * (tr_A2B_sc + tr_A2B_R) == trB + Q(n - 2) * T
        tr_A3B = sum(Q(A3[i][j]) * B[j][i] for i in range(n) for j in range(n))
        assert Q(27) * tr_A3B == Q(3) * (T + Q(1)) * Q(E_cnt) - Q(n) * (Q(2) * T + Q(1)) + Q(3) * T - trB

        # 3. Exact mixed-sign Farkas dual witness certifying not(B >= 0):
        #    Pick any negative entry B[p][q] < 0; take y = column p of B^T = row p of B!
        #    Then (N^T y)_k = (B N)_pk = delta_{pk} >= 0, and y_q = B[p][q] < 0!
        neg_pair = next(((p, q) for p in range(n) for q in range(n) if B[p][q] < Q(0)), None)
        assert neg_pair is not None
        p_neg, q_neg = neg_pair
        # Wait: N^T y = e_p requires y = (N^T)^{-1} e_p = B^T e_p = row p of B!
        y_farkas = [B[p_neg][k] for k in range(n)]
        for k in range(n):
            nty_k = sum(N[i][k] * y_farkas[i] for i in range(n))
            assert nty_k == (Q(1) if k == p_neg else Q(0)) and nty_k >= Q(0)
        assert y_farkas[q_neg] < Q(0)

        # 4. Primal-dual stationary reciprocity C_x = m^T M m_tilde = sum m_i m_tilde_i / x_i = sum m_i m_tilde_i / y_i
        #    AND exact B^T (h - 1) = m, B (h_tilde - 1) = m_tilde, (h - 1)^T B (h_tilde - 1) = C_x - 1!
        if two_pos_laws:
            rp = eval_digraph_exact(A)
            A_rev = [[A[j][i] for j in range(n)] for i in range(n)]
            rd = eval_digraph_exact(A_rev)
            x, m, h = rp["x"], rp["m"], rp["h"]
            y, mt, ht = rd["x"], rd["m"], rd["h"]
            M = rp["M"]
            Cx = sum(m[i] * M[i][j] * mt[j] for i in range(n) for j in range(n))
            Cx_x = sum(fdiv(m[i] * mt[i], x[i]) for i in range(n))
            Cx_y = sum(fdiv(m[i] * mt[i], y[i]) for i in range(n))
            assert Cx == Cx_x == Cx_y
            # Verify B^T (h - 1) = m and B (ht - 1) = mt
            for j in range(n):
                assert sum(B[i][j] * (h[i] - Q(1)) for i in range(n)) == m[j]
            for i in range(n):
                assert sum(B[i][j] * (ht[j] - Q(1)) for j in range(n)) == mt[i]
            bilin = sum((h[i] - Q(1)) * B[i][j] * (ht[j] - Q(1)) for i in range(n) for j in range(n))
            assert bilin == Cx - Q(1)
            if name in ("G7_asym", "G8_diff"):
                assert rp["C"] < Q(1) and rd["C"] < Q(1) and Cx > Q(1)
                print(
                    f"  {name:8s}: C={dec_str(rp['C'],6)}, C_tilde={dec_str(rd['C'],6)}, "
                    f"C_x={Cx} ({dec_str(Cx,6)}) > 1 (x!=y: {x!=y}, m!=mt: {m!=mt}), tr(A2B), tr(A3B), Farkas EXACT."
                )

    # 5. Primal-dual reciprocity & 2x2 Schur-complement negativity on Astra 120 M_*(263)
    K = [
        [Q(12), Q(-66), Q(53)],
        [Q(135), Q(12), Q(-148)],
        [Q(-115), Q(98), Q(16)],
    ]
    D = 263
    M263 = [[Q(1) - fdiv(K[i][j], Q(D)) for j in range(3)] for i in range(3)]
    M263T = [[M263[j][i] for j in range(3)] for i in range(3)]
    N263 = [[M263[i][j] - Q(1) for j in range(3)] for i in range(3)]
    B263 = invert_matrix(N263)
    assert B263 is not None and all(B263[i][j] > Q(0) for i in range(3) for j in range(3))
    rp263 = eval_quotient_exact(M263)
    rd263 = eval_quotient_exact(M263T)
    assert rp263 is not None and rd263 is not None
    x, m, h = rp263["x"], rp263["m"], rp263["h"]
    y, mt, ht = rd263["x"], rd263["m"], rd263["h"]
    Cx263 = sum(m[i] * M263[i][j] * mt[j] for i in range(3) for j in range(3))
    assert Cx263 == sum(fdiv(m[i] * mt[i], x[i]) for i in range(3))
    assert Cx263 == sum(fdiv(m[i] * mt[i], y[i]) for i in range(3))
    assert Cx263 - Q(1) == sum((h[i] - Q(1)) * B263[i][j] * (ht[j] - Q(1)) for i in range(3) for j in range(3))
    # Every 2x2 Schur complement (N_{V\{k}})^{-1} has strictly negative entry (certifying B is not TP_2 / CP!)
    for k_del in range(3):
        idx = [i for i in range(3) if i != k_del]
        S2 = [
            [B263[i][j] - fdiv(B263[i][k_del] * B263[k_del][j], B263[k_del][k_del]) for j in idx]
            for i in idx
        ]
        Nsub = [[N263[i][j] for j in idx] for i in idx]
        # Verify S2 * Nsub = I_2
        for a in range(2):
            for b in range(2):
                assert sum(S2[a][c] * Nsub[c][b] for c in range(2)) == (Q(1) if a == b else Q(0))
        assert min(S2[a][b] for a in range(2) for b in range(2)) < Q(0)
    print(f"  Astra120 M_*(263): B > 0, C_x={dec_str(Cx263, 6)}, all three 2x2 Schur complements have negative entries (EXACT).")
    print("  Verified G29 cyclotomic SBA + 5 additional invertible digraphs (full matrix 9 A^2 B, 9 B A^2, trace A^2 B, A^3 B, Farkas).")


def main() -> int:
    suite_1()
    suite_2()
    suite_3()
    suite_4()
    suite_5()
    suite_6()
    print("\nALL 6 NEON 166 EXACT ZERO-FLOAT SUITES PASSED.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
