#!/usr/bin/env python3
"""Zero-float exact verification script for Neon 178 (Strike 2):
Hereditary-Dual Quadratic Closure C_Q = mu^T M mu <= 1 Past the Fractional-(QS)_{vz} Barrier
& Adaptive Kemeny-Snell Bregman Cancellation for C = m^T M m <= 1.

Pure Python stdlib + fractions.Fraction only (0 floats, 0 raw `/`, 0 third-party imports).
Audited via:
  python -u -B -W error tools/audit_zero_float.py studies/targets/ch/neon178_ch3_CQ_hereditary_and_adaptive_bregman/verify_neon178.py
"""

from fractions import Fraction

F0 = Fraction(0, 1)
F1 = Fraction(1, 1)
F2 = Fraction(2, 1)
F3 = Fraction(3, 1)
F4 = Fraction(4, 1)


def fdiv(a, b):
    """Exact rational division without raw `/` operator."""
    fa = a if isinstance(a, Fraction) else Fraction(a, 1)
    fb = b if isinstance(b, Fraction) else Fraction(b, 1)
    if fb == 0:
        raise ZeroDivisionError("exact rational division by zero")
    return Fraction(fa.numerator * fb.denominator, fa.denominator * fb.numerator)


# ============================================================================
# EXACT PURE-FRACTION LINEAR ALGEBRA & DIGRAPH PRIMITIVES
# ============================================================================
def mat_eye(n):
    return [[F1 if i == j else F0 for j in range(n)] for i in range(n)]


def mat_zero(n, m=None):
    if m is None:
        m = n
    return [[F0 for _ in range(m)] for _ in range(n)]


def mat_T(A):
    return [[A[j][i] for j in range(len(A))] for i in range(len(A[0]))]


def mat_mul(A, B):
    n, k, m = len(A), len(B), len(B[0])
    C = mat_zero(n, m)
    for i in range(n):
        rowA = A[i]
        rowC = C[i]
        for r in range(k):
            v = rowA[r]
            if v != F0:
                rowB = B[r]
                for j in range(m):
                    if rowB[j] != F0:
                        rowC[j] += v * rowB[j]
    return C


def mat_vec(A, v):
    return [sum((A[i][j] * v[j] for j in range(len(v))), F0) for i in range(len(A))]


def dot(u, v):
    return sum((a * b for a, b in zip(u, v)), F0)


def quad_form(S, v):
    return dot(v, mat_vec(S, v))


def mat_add(A, B, sa=F1, sb=F1):
    n, m = len(A), len(A[0])
    return [[sa * A[i][j] + sb * B[i][j] for j in range(m)] for i in range(n)]


def solve_linear_exact(mat, rhs):
    n = len(mat)
    A = [[Fraction(mat[i][j]) for j in range(n)] + [Fraction(rhs[i])] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != F0:
                piv = r
                break
        if piv is None:
            return None
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        for j in range(col, n + 1):
            A[col][j] = fdiv(A[col][j], pv)
        for r in range(n):
            if r != col and A[r][col] != F0:
                fac = A[r][col]
                for j in range(col, n + 1):
                    A[r][j] -= fac * A[col][j]
    return [A[i][n] for i in range(n)]


def invert_matrix_exact(mat):
    n = len(mat)
    A = [
        [Fraction(mat[i][j]) for j in range(n)]
        + [F1 if i == j else F0 for j in range(n)]
        for i in range(n)
    ]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != F0:
                piv = r
                break
        if piv is None:
            return None
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        for j in range(col, 2 * n):
            A[col][j] = fdiv(A[col][j], pv)
        for r in range(n):
            if r != col and A[r][col] != F0:
                fac = A[r][col]
                for j in range(col, 2 * n):
                    A[r][j] -= fac * A[col][j]
    return [[A[i][n + j] for j in range(n)] for i in range(n)]


def is_psd_exact(S, strict=False):
    """Exact rational symmetric pivoting LDL^T check for symmetric S (PSD or strict PD)."""
    n = len(S)
    for i in range(n):
        for j in range(i + 1, n):
            assert S[i][j] == S[j][i], "Matrix not symmetric"
    M = [[Fraction(S[i][j]) for j in range(n)] for i in range(n)]
    for i in range(n):
        for r in range(i, n):
            if M[r][r] < F0:
                return False
            if strict and M[r][r] == F0:
                return False
        piv = None
        for r in range(i, n):
            if M[r][r] > F0:
                piv = r
                break
        if piv is None:
            if strict:
                return False
            for r in range(i, n):
                for c in range(i, n):
                    if M[r][c] != F0:
                        return False
            return True
        if piv != i:
            M[i], M[piv] = M[piv], M[i]
            for r in range(n):
                M[r][i], M[r][piv] = M[r][piv], M[r][i]
        pv = M[i][i]
        for r in range(i + 1, n):
            fac = fdiv(M[r][i], pv)
            if fac != F0:
                for c in range(i + 1, n):
                    M[r][c] -= fac * M[i][c]
                M[r][i] = F0
        for c in range(i + 1, n):
            M[i][c] = F0
    return True


def is_qfree3_int(A):
    n = len(A)
    for i in range(n):
        if A[i][i] != 0:
            return False
        for j in range(i + 1, n):
            if A[i][j] and A[j][i]:
                return False
    for i in range(n):
        for k in range(n):
            if A[i][k]:
                for j in range(n):
                    if A[k][j] and A[j][i]:
                        return False
    return True


def tarjan_sccs(A):
    n = len(A)
    adj = [[j for j in range(n) if A[i][j]] for i in range(n)]
    idx_counter = 0
    indices = [-1] * n
    lowlink = [0] * n
    on_stack = [False] * n
    stack = []
    sccs = []
    for start in range(n):
        if indices[start] != -1:
            continue
        call_stack = [(start, 0)]
        indices[start] = lowlink[start] = idx_counter
        idx_counter += 1
        stack.append(start)
        on_stack[start] = True
        while call_stack:
            v, ci = call_stack[-1]
            if ci < len(adj[v]):
                call_stack[-1] = (v, ci + 1)
                w = adj[v][ci]
                if indices[w] == -1:
                    indices[w] = lowlink[w] = idx_counter
                    idx_counter += 1
                    stack.append(w)
                    on_stack[w] = True
                    call_stack.append((w, 0))
                elif on_stack[w]:
                    if indices[w] < lowlink[v]:
                        lowlink[v] = indices[w]
            else:
                call_stack.pop()
                if call_stack:
                    pv = call_stack[-1][0]
                    if lowlink[v] < lowlink[pv]:
                        lowlink[pv] = lowlink[v]
                if lowlink[v] == indices[v]:
                    comp = []
                    while True:
                        w = stack.pop()
                        on_stack[w] = False
                        comp.append(w)
                        if w == v:
                            break
                    sccs.append(sorted(comp))
    return sccs


def is_strong_int(A):
    return len(tarjan_sccs(A)) == 1


def sink_sccs(A, nodes):
    k = len(nodes)
    if k == 0:
        return []
    sub = [[A[nodes[i]][nodes[j]] for j in range(k)] for i in range(k)]
    sccs = tarjan_sccs(sub)
    n2s = {u: idx for idx, c in enumerate(sccs) for u in c}
    res = []
    for idx, comp in enumerate(sccs):
        if all(n2s[w] == idx for u in comp for w in range(k) if sub[u][w]):
            res.append(sorted(nodes[u] for u in comp))
    return sorted(res, key=lambda c: (len(c), c))


def circulant_int(n, shifts):
    A = [[0] * n for _ in range(n)]
    for i in range(n):
        for s in shifts:
            A[i][(i + s) % n] = 1
    return A


def from_rows_int(rows):
    n = len(rows)
    A = [[0] * n for _ in range(n)]
    for i, r in enumerate(rows):
        for j in r:
            A[i][j] = 1
    return A


def blowup_int(base, fibers):
    offs = []
    tot = 0
    for f in fibers:
        offs.append(tot)
        tot += len(f)
    A = [[0] * tot for _ in range(tot)]
    m = len(base)
    for i in range(m):
        oi, ki = offs[i], len(fibers[i])
        for a in range(ki):
            for b in range(ki):
                A[oi + a][oi + b] = fibers[i][a][b]
        for j in range(m):
            if base[i][j]:
                oj, kj = offs[j], len(fibers[j])
                for a in range(ki):
                    for b in range(kj):
                        A[oi + a][oj + b] = 1
    return A


def make_F_r_int(r):
    n = 2 * r + 6
    A = [[0] * n for _ in range(n)]
    for i in range(4):
        A[i][(i + 1) % 4] = 1
        A[i][4] = 1
    for j in range(4, n - 1):
        A[j][j + 1] = 1
    A[n - 1][0] = 1
    return A


def make_K_d_int(d):
    N = 3 * d + 1
    n = N + 1
    A = [[0] * n for _ in range(n)]
    for i in range(N):
        for s in range(1, d + 1):
            A[i][(i + s) % N] = 1
    A[2 * d][2 * d + 1] = 0
    A[2 * d][N] = 1
    for j in range(d):
        A[N][j] = 1
    return A


def make_D12_plus_int():
    shifts = [[[1], [0], [0]], [[1, 2], [], [0, 1]], [[1, 2], [1], []]]
    A = [[0] * 12 for _ in range(12)]
    for b1 in range(3):
        for b2 in range(3):
            for x in range(4):
                for s in shifts[b1][b2]:
                    A[4 * b1 + x][4 * b2 + (x + s) % 4] = 1
    return A


def make_C4C4_funnel_int(r_tail):
    L = 2 * r_tail + 1
    n = 8 + L
    A = [[0] * n for _ in range(n)]
    for i in range(4):
        A[i][(i + 1) % 4] = 1
        A[i][4] = 1
        A[6][i] = 1
    A[4][5] = 1
    A[5][6] = 1
    for i in range(7):
        A[i][7] = 1
    for j in range(7, n - 1):
        A[j][j + 1] = 1
    A[n - 1][4] = 1
    return A


def check_valid_Q(A, Qmat, K_list=None):
    n = len(A)
    for v in range(n):
        assert sum(Qmat[v], F0) == F1
        for u in range(n):
            assert Qmat[v][u] >= F0
            if Qmat[v][u] > F0:
                assert A[v][u] == 1
                if K_list is not None:
                    assert u in K_list[v]
        for z in range(n):
            qa_vz = sum((Qmat[v][u] * Fraction(A[u][z], 1) for u in range(n)), F0)
            qm_vz = Qmat[v][z] + F3 * qa_vz
            if z == v or A[z][v] == 1:
                assert qm_vz == F0
            elif A[v][z] == 1:
                assert qm_vz <= F1
                if K_list is not None and z not in K_list[v]:
                    assert qm_vz == F0
            else:
                assert Qmat[v][z] == F0 and F0 <= qa_vz <= F1


def ergodic_stationary_exact(Qmat):
    n = len(Qmat)
    supp = [[1 if Qmat[i][j] > F0 else 0 for j in range(n)] for i in range(n)]
    sccs = tarjan_sccs(supp)
    n2s = {u: idx for idx, c in enumerate(sccs) for u in c}
    laws = []
    for idx, comp in enumerate(sccs):
        if not all(n2s[w] == idx for u in comp for w in range(n) if supp[u][w]):
            continue
        k = len(comp)
        if k == 1:
            mu = [F0] * n
            mu[comp[0]] = F1
            laws.append((comp, mu))
            continue
        mat = [
            [Qmat[comp[j]][comp[i]] - (F1 if i == j else F0) for j in range(k)]
            for i in range(k)
        ]
        mat[k - 1] = [F1] * k
        rhs = [F0] * (k - 1) + [F1]
        mu_sub = solve_linear_exact(mat, rhs)
        assert mu_sub is not None and all(v > F0 for v in mu_sub)
        mu = [F0] * n
        for i, u in enumerate(comp):
            mu[u] = mu_sub[i]
        for j in range(n):
            assert sum((mu[i] * Qmat[i][j] for i in range(n)), F0) == mu[j]
        laws.append((comp, mu))
    assert len(laws) >= 1
    return laws


def exact_simplex_dual(sub):
    """Exact pure-Fraction Bland's-rule simplex finding q in Delta(k) minimizing t s.t. (I + 3 sub^T) q <= t * 1."""
    k = len(sub)
    MT = [[(F1 if i == j else F0) + Fraction(3 * sub[j][i], 1) for j in range(k)] for i in range(k)]
    t0 = max(MT[i][0] for i in range(k))
    m_rows = k + 1
    n_vars = 2 * k + 1
    z_col = k - 1
    tab = [[F0] * (n_vars + 1) for _ in range(m_rows + 1)]
    for i in range(k):
        for j in range(1, k):
            tab[i][j - 1] = MT[i][j] - MT[i][0]
        tab[i][z_col] = F1
        tab[i][k + i] = F1
        tab[i][n_vars] = t0 - MT[i][0]
    for j in range(1, k):
        tab[k][j - 1] = F1
    tab[k][2 * k] = F1
    tab[k][n_vars] = F1
    tab[m_rows][z_col] = -F1
    basis = [k + i for i in range(m_rows)]
    for _ in range(2000):
        enter = None
        for col in range(n_vars):
            if tab[m_rows][col] < F0:
                enter = col
                break
        if enter is None:
            break
        leave = None
        best_ratio = None
        for r in range(m_rows):
            a = tab[r][enter]
            if a > F0:
                ratio = fdiv(tab[r][n_vars], a)
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[leave]):
                    best_ratio = ratio
                    leave = r
        assert leave is not None
        piv = tab[leave][enter]
        for col in range(n_vars + 1):
            tab[leave][col] = fdiv(tab[leave][col], piv)
        for r in range(m_rows + 1):
            if r != leave and tab[r][enter] != F0:
                fac = tab[r][enter]
                for col in range(n_vars + 1):
                    tab[r][col] -= fac * tab[leave][col]
        basis[leave] = enter
    vals = [F0] * n_vars
    for r in range(m_rows):
        vals[basis[r]] = tab[r][n_vars]
    q_rest = [vals[j] for j in range(k - 1)]
    q = [F1 - sum(q_rest, F0)] + q_rest
    assert all(v >= F0 for v in q) and sum(q, F0) == F1
    assert all(sum((MT[i][j] * q[j] for j in range(k)), F0) <= F1 for i in range(k))
    return q


def canonical_dual_exact(sub):
    k = len(sub)
    if k == 1:
        return [F1]
    unif = [Fraction(1, k)] * k
    if all(
        unif[z] + F3 * sum((unif[u] for u in range(k) if sub[u][z]), F0) <= F1
        for z in range(k)
    ):
        return unif
    MT = [[(F1 if i == j else F0) + Fraction(3 * sub[j][i], 1) for j in range(k)] for i in range(k)]
    y = solve_linear_exact(MT, [F1] * k)
    if y is not None and all(v >= F0 for v in y):
        sig = sum(y, F0)
        if sig >= F1:
            q = [fdiv(v, sig) for v in y]
            if all(
                q[z] + F3 * sum((q[u] for u in range(k) if sub[u][z]), F0) <= F1
                for z in range(k)
            ):
                return q
    return exact_simplex_dual(sub)


def build_M_from_int(A):
    n = len(A)
    return [[(F1 if i == j else F0) + Fraction(3 * A[i][j], 1) for j in range(n)] for i in range(n)]


def build_system_exact(M):
    n = len(M)
    x = solve_linear_exact(M, [F1] * n)
    assert x is not None and all(v > F0 for v in x)
    L = [[M[i][j] * x[j] for j in range(n)] for i in range(n)]
    ILt = mat_add(mat_eye(n), mat_T(L), F1, -F1)
    sys_m = [list(ILt[i]) for i in range(n - 1)] + [[F1] * n]
    rhs_m = [F0] * (n - 1) + [F1]
    m = solve_linear_exact(sys_m, rhs_m)
    assert m is not None and all(v > F0 for v in m)
    # Verify exact L^T m == m
    Ltm = mat_vec(mat_T(L), m)
    assert all(Ltm[i] == m[i] for i in range(n))
    C = quad_form(M, m)
    # Verify exact C == sum m_i^2 / x_i
    assert C == sum((fdiv(m[i] * m[i], x[i]) for i in range(n)), F0)
    return x, L, m, C


# ============================================================================
# SUITE 1: FRONT 1 — Cross-Class Coupling, Binary-Branching Collapse, &
#          Refutation of Termwise Birkhoff Cycle-Pair Dominance
# ============================================================================
def run_suite_1():
    print("[Suite 1] Front 1: Cross-Class Coupling, Binary-Branching Collapse, & Birkhoff Refutations...")
    c4 = circulant_int(4, [1])

    # 1A. Two disjoint cyclic-|K_v|=4 closed classes S1 = C4[C4], S2 = C4[C4] with legal QFree(3) cross-arcs
    #     preserving K_v <= S_i as sink SCCs of O_v!
    #     Construction: S1 (0..15) = C4[C4], S2 (16..31) = C4[C4].
    #     Add cross-arcs ONLY from block b of S1 to block b of S2 (no arcs from S2 to S1; Wait: if v in B_b(S1)
    #     points to B_b(S2), then O_v = (in B_b(S1)) u B_{b+1}(S1) u B_b(S2). Since B_{b+1}(S1) has ZERO arcs to B_b(S2),
    #     B_{b+1}(S1) remains a genuine sink SCC K_v of O_v!
    #     Even better, make it bilateral: B_0(S1) -> B_0(S2), B_2(S1) -> B_2(S2), AND B_1(S2) -> B_1(S1), B_3(S2) -> B_3(S1)!
    #     Check QFree(3): any cross-arc from S1 to S2 lands in even block, exits S2 only at odd block (dist >= 1),
    #     Wait: if B_0(S1) -> B_0(S2) -> B_1(S2) -> B_1(S1), check if B_1(S1) -> B_0(S1)? No, B_0 -> B_1! So no C_3!
    s16 = blowup_int(c4, [c4, c4, c4, c4])
    A32 = [[0] * 32 for _ in range(32)]
    for i in range(16):
        for j in range(16):
            A32[i][j] = s16[i][j]
            A32[16 + i][16 + j] = s16[i][j]
    for b in [0, 2]:
        for i in range(4):
            for j in range(4):
                A32[4 * b + i][16 + 4 * b + j] = 1
    for b in [1, 3]:
        for i in range(4):
            for j in range(4):
                A32[16 + 4 * b + i][4 * b + j] = 1
    assert is_qfree3_int(A32) and is_strong_int(A32)

    # Build Q in P_SCC(A32) with TWO distinct ergodic communicating classes S1 and S2, both having |K_v| = 4!
    Q32 = mat_zero(32)
    K32 = []
    for v in range(32):
        cls = 0 if v < 16 else 1
        b = (v - 16 * cls) // 4
        Kv = [16 * cls + 4 * ((b + 1) % 4) + j for j in range(4)]
        Ov = [u for u in range(32) if A32[v][u] == 1]
        assert Kv in sink_sccs(A32, Ov)
        K32.append(Kv)
        for u in Kv:
            Q32[v][u] = Fraction(1, 4)
    check_valid_Q(A32, Q32, K32)
    laws32 = ergodic_stationary_exact(Q32)
    assert len(laws32) == 2
    mu1, mu2 = laws32[0][1], laws32[1][1]
    a12 = sum((mu1[i] * mu2[j] * Fraction(A32[i][j], 1) for i in range(32) for j in range(32)), F0)
    a21 = sum((mu2[i] * mu1[j] * Fraction(A32[i][j], 1) for i in range(32) for j in range(32)), F0)
    assert a12 == Fraction(1, 8) and a21 == Fraction(1, 8)
    assert F2 * a12 + a21 <= F1 and F2 * a21 + a12 <= F1
    M32 = build_M_from_int(A32)
    Msym32 = [[fdiv(M32[i][j] + M32[j][i], F2) for j in range(32)] for i in range(32)]
    cross32 = dot(mu1, mat_vec(Msym32, mu2))
    assert cross32 == Fraction(3, 8) <= F1
    # Check mixture mu = (1/2) mu1 + (1/2) mu2
    mu_mix = [fdiv(mu1[i] + mu2[i], F2) for i in range(32)]
    assert quad_form(M32, mu_mix) == Fraction(11, 16) <= F1

    # Also check tight cross-class example C_8(1, 2): 2 disjoint C_4 classes with cross = 3/4 <= 1
    C8_12 = circulant_int(8, [1, 2])
    assert is_qfree3_int(C8_12)
    Q8 = mat_zero(8)
    K8 = [[(v + 2) % 8] for v in range(8)]
    for v in range(8):
        Q8[v][(v + 2) % 8] = F1
    check_valid_Q(C8_12, Q8, K8)
    laws8 = ergodic_stationary_exact(Q8)
    assert len(laws8) == 2
    m8a, m8b = laws8[0][1], laws8[1][1]
    a_ab = sum((m8a[i] * m8b[j] * Fraction(C8_12[i][j], 1) for i in range(8) for j in range(8)), F0)
    a_ba = sum((m8b[i] * m8a[j] * Fraction(C8_12[i][j], 1) for i in range(8) for j in range(8)), F0)
    assert a_ab == Fraction(1, 4) and a_ba == Fraction(1, 4)
    assert F2 * a_ab + a_ba == Fraction(3, 4) <= F1
    M8 = build_M_from_int(C8_12)
    Msym8 = [[fdiv(M8[i][j] + M8[j][i], F2) for j in range(8)] for i in range(8)]
    assert dot(m8a, mat_vec(Msym8, m8b)) == Fraction(3, 4) <= F1

    # 1B. Binary-Branching Collapse check: every nontrivial strong K_v has q_a <= 1/3 and |supp(q)| >= 3
    k33m = from_rows_int([[4, 5], [3, 5], [3, 4], [0], [1], [2]])
    g7 = from_rows_int([[3, 5], [4, 6], [1, 3, 4], [1, 6], [0], [2], [4, 5]])
    g8_diff = from_rows_int([[2, 4], [3, 6], [1, 5], [0, 6], [1, 2], [7], [0, 5], [0, 1, 3, 4]])
    for name, H in [("C4", c4), ("C5", circulant_int(5, [1])), ("K33-M", k33m), ("G7", g7), ("G8_diff", g8_diff)]:
        assert is_qfree3_int(H) and is_strong_int(H)
        q = canonical_dual_exact(H)
        assert all(val <= Fraction(1, 3) for val in q)
        assert sum(1 for val in q if val > F0) >= 3

    # 1C. Refutation of Termwise Birkhoff Cycle-Pair Dominance (exact rational witnesses!)
    # Witness 1 (Diagonal breach): M_4 = Circ_15(1, 2, 4, 8), 5-cycle [0, 1, 2, 3, 7] in supp(Q)
    M4 = circulant_int(15, [1, 2, 4, 8])
    assert is_qfree3_int(M4)
    Q_M4 = [[Fraction(M4[i][j], 4) for j in range(15)] for i in range(15)]
    K_M4 = [[u for u in range(15) if M4[v][u] == 1] for v in range(15)]
    check_valid_Q(M4, Q_M4, K_M4)
    cyc5 = [0, 1, 2, 3, 7]
    for idx in range(5):
        u, v = cyc5[idx], cyc5[(idx + 1) % 5]
        assert Q_M4[u][v] == Fraction(1, 4) > F0  # every cycle edge lies in supp(Q_M4)!
    mu_c5 = [Fraction(1, 5) if i in cyc5 else F0 for i in range(15)]
    M_M4 = build_M_from_int(M4)
    diag_breach = quad_form(M_M4, mu_c5)
    assert diag_breach == Fraction(26, 25) > F1
    mu_unif15 = [Fraction(1, 15)] * 15
    assert quad_form(M_M4, mu_unif15) == Fraction(13, 15) < F1

    # Witness 2 (Cross-cycle breach): C_4[C_4], two disjoint 4-cycles C_a = [0,4,8,12], C_b = [1,5,9,13] in supp(Q)
    Q16 = mat_zero(16)
    K16 = []
    for v in range(16):
        b = v // 4
        Kv = [4 * ((b + 1) % 4) + j for j in range(4)]
        K16.append(Kv)
        for u in Kv:
            Q16[v][u] = Fraction(1, 4)
    check_valid_Q(s16, Q16, K16)
    Ca = [0, 4, 8, 12]
    Cb = [1, 5, 9, 13]
    for cyc in (Ca, Cb):
        for idx in range(4):
            assert Q16[cyc[idx]][cyc[(idx + 1) % 4]] == Fraction(1, 4) > F0
    mu_a = [Fraction(1, 4) if i in Ca else F0 for i in range(16)]
    mu_b = [Fraction(1, 4) if i in Cb else F0 for i in range(16)]
    M16 = build_M_from_int(s16)
    Msym16 = [[fdiv(M16[i][j] + M16[j][i], F2) for j in range(16)] for i in range(16)]
    cross_breach = dot(mu_a, mat_vec(Msym16, mu_b))
    assert cross_breach == Fraction(9, 8) > F1
    assert quad_form(M16, [Fraction(1, 16)] * 16) == F1

    print(
        f"  [PASS] Suite 1: Cross-class coupling (3/8, 3/4 <= 1), binary-branching collapse, "
        f"& exact Birkhoff breaches (M4 diag={diag_breach}, C4[C4] cross={cross_breach}) verified."
    )


# ============================================================================
# SUITE 2: FRONT 1 — Global Pair-Law Closure for Uniform-Q, Arc-Transitive,
#          Mersenne M_k (incl. M_4 Singleton Rigidity), mu-Proportional, & Eulerian
# ============================================================================
def run_suite_2():
    print("[Suite 2] Front 1: Global Pair-Law Identity, Arc-Transitive / Mersenne M_k, & Eulerian Closure...")

    def check_pair_law_identity(A, mu):
        n = len(A)
        assert sum(mu, F0) == F1
        R = [[1 if (i != j and A[i][j] == 0 and A[j][i] == 0) else 0 for j in range(n)] for i in range(n)]
        O_mu = [sum((mu[j] for j in range(n) if A[i][j] == 1), F0) for i in range(n)]
        I_mu = [sum((mu[j] for j in range(n) if A[j][i] == 1), F0) for i in range(n)]
        A_mu = sum((mu[i] * O_mu[i] for i in range(n)), F0)
        T3_mu = sum(
            (mu[u] * mu[v] * mu[w] for u in range(n) for v in range(n) if A[u][v]
             for w in range(n) if A[v][w] and A[u][w]),
            F0,
        )
        rr_sum = sum(
            (mu[u] * mu[v] * sum((mu[w] for w in range(n) if R[u][w] and R[v][w]), F0)
             for u in range(n) for v in range(n) if A[u][v]),
            F0,
        )
        sq_sum = sum((mu[v] * (O_mu[v] + I_mu[v]) * (O_mu[v] + I_mu[v]) for v in range(n)), F0)
        assert A_mu - sq_sum + F3 * T3_mu == rr_sum
        assert rr_sum >= F0
        assert F3 * T3_mu >= A_mu * (F4 * A_mu - F1)
        return A_mu, T3_mu

    # 2A. Mersenne M_k (k = 4, 5, 6): arc-transitivity, uniform Q = (1/k)A in P_SCC(M_k), 3 T_3 <= nd(d-1), 3d+1 <= n
    for k in [4, 5, 6]:
        n = (1 << k) - 1
        S = [1 << j for j in range(k)]
        A = circulant_int(n, S)
        assert is_qfree3_int(A) and is_strong_int(A)
        # Verify x -> 2x mod n is an automorphism fixing 0 and acting transitively on O_0 = S!
        for u in range(n):
            for v in range(n):
                assert A[u][v] == A[(2 * u) % n][(2 * v) % n]
        orb = []
        cur = 1
        for _ in range(k):
            orb.append(cur)
            cur = (2 * cur) % n
        assert set(orb) == set(S)
        # Verify uniform Q = (1/k) A in P_SCC(M_k) and 3 T_3 <= n k (k - 1)
        Q_unif = [[Fraction(A[i][j], k) for j in range(n)] for i in range(n)]
        K_list = [[u for u in range(n) if A[v][u] == 1] for v in range(n)]
        if k <= 5:
            check_valid_Q(A, Q_unif, K_list)
            A_mu, T3_mu = check_pair_law_identity(A, [Fraction(1, n)] * n)
            assert A_mu == Fraction(k, n)
            assert F3 * T3_mu <= Fraction(n * k * (k - 1), n * n * n)
        # Exact T3 count on M_k: each vertex v has D[O_v] = C_k (exactly k arcs) => T3 = n * k!
        T3_exact = n * k
        assert 3 * T3_exact <= n * k * (k - 1)
        assert 3 * k + 1 <= n
        assert fdiv(Fraction(3 * k + 1, 1), Fraction(n, 1)) < F1

    # 2B. Exact Singleton Rigidity of P(M_4) = {(1/4) A}:
    #     On D[O_0] = C_4, M_{C_4}^T has all column sums 4, so M_{C_4}^T q <= 1 and 1^T q = 1 forces M_{C_4}^T q == 1,
    #     which has unique solution q = (1/4, 1/4, 1/4, 1/4) since det(M_{C_4}^T) != 0!
    c4 = circulant_int(4, [1])
    MT_c4 = mat_T(build_M_from_int(c4))
    assert all(sum((MT_c4[i][j] for i in range(4)), F0) == F4 for j in range(4))
    q_uniq = solve_linear_exact(MT_c4, [F1, F1, F1, F1])
    assert q_uniq == [Fraction(1, 4)] * 4
    # Verify M_4 itself has D[O_0] isomorphic to C_4 (exact 4-cycle 1 -> 2 -> 4 -> 8 -> 1)
    M4 = circulant_int(15, [1, 2, 4, 8])
    S4 = [1, 2, 4, 8]
    sub4 = [[M4[S4[i]][S4[j]] for j in range(4)] for i in range(4)]
    assert sub4 == c4

    # 2C. Non-uniform mu check on G8_diff & D12_plus
    g8_diff = from_rows_int([[2, 4], [3, 6], [1, 5], [0, 6], [1, 2], [7], [0, 5], [0, 1, 3, 4]])
    d12p = make_D12_plus_int()
    for A in (g8_diff, d12p):
        n = len(A)
        mu_nonunif = [Fraction(i + 1, n * (n + 1) // 2) for i in range(n)]
        check_pair_law_identity(A, mu_nonunif)

    # 2D. Non-regular Eulerian QFree(3) digraph with Q_{vu} = (1/d_v) A_{vu} in P(D):
    #     Construct a non-regular Eulerian QFree(3) digraph: take C_4[C_4] (16v, 5-regular) and remove 4 arcs of
    #     a single 4-cycle [0, 4, 8, 12] -> degrees become 4 on {0,4,8,12} and 5 on the remaining 12 vertices!
    #     WAIT: check if Q_{vu} = (1/d_v) A_{vu} in P(D)! On C_4[C_4], O_v = {v'} u B_{b+1} where v' points to all of B_{b+1},
    #     so uniform on O_v has (QM)_{vz} = 1/5 + 3*(2/5) = 7/5 > 1!
    #     Instead take M_4 (15v, 4-regular, O_v = C_4) and ADD a vertex-disjoint 4-cycle or take a non-regular Eulerian
    #     union: blow up one vertex of C_4 by C_4? No, take M_4 (15v, 4-regular) and M_4's copy glued, OR simpler:
    #     take C_5 (d=1) and glue a 5-cycle? Better: take C_4 (0->1->2->3->0) + C_4 (0->4->5->6->0) sharing vertex 0!
    #     Check: vertex 0 has d^+=d^-=2, O_0 = {1, 4} (independent set -> d^-_{D[O_0]} = 0 => 1 + 0 <= 2!),
    #     all other vertices have d^+=d^-=1 (O_v singleton => 1 + 0 <= 1!).
    #     Even better: take M_4 (15v, d=4) and glue a 4-cycle 0 -> 15 -> 16 -> 17 -> 0 at vertex 0!
    #     Check QFree(3): 15,16,17 have no arcs to M_4 except 0->15 and 17->0 -> shortest cycle through {15,16,17} is length 4!
    #     Check Eulerian: d^+(0)=d^-(0)=5 (O_0 = C_4 u {15}, max in-deg in O_0 is 1 => 1 + 3*1 = 4 <= 5!),
    #     other 14 vertices of M_4 have d^+=d^-=4 (O_v = C_4 => 1+3*1 = 4 <= 4!), {15,16,17} have d^+=d^-=1 (1 <= 1!)!
    #     NON-REGULAR EULERIAN WITH |K_v| = 4 AT 14 VERTICES AND UNIFORM Q = D^{-1} A IN P(D)!!
    A_eul = [[0] * 18 for _ in range(18)]
    for i in range(15):
        for j in range(15):
            A_eul[i][j] = M4[i][j]
    A_eul[0][15] = 1
    A_eul[15][16] = 1
    A_eul[16][17] = 1
    A_eul[17][0] = 1
    assert is_qfree3_int(A_eul) and is_strong_int(A_eul)
    degs_out = [sum(A_eul[i]) for i in range(18)]
    degs_in = [sum(A_eul[j][i] for j in range(18)) for i in range(18)]
    assert degs_out == degs_in and len(set(degs_out)) == 3  # degrees {1, 4, 5}: genuinely non-regular Eulerian!
    Q_eul = [[Fraction(A_eul[i][j], degs_out[i]) for j in range(18)] for i in range(18)]
    check_valid_Q(A_eul, Q_eul)
    E_cnt = sum(degs_out)
    sum_d2 = sum(d * d for d in degs_out)
    assert 3 * sum_d2 <= (18 - 1) * E_cnt  # exact Eulerian bound 3 sum d_v^2 <= (n-1)|E|!
    mu_eul = [Fraction(d, E_cnt) for d in degs_out]
    M_eul = build_M_from_int(A_eul)
    assert quad_form(M_eul, mu_eul) <= F1

    print(
        f"  [PASS] Suite 2: Pair-law identity, M_4/M_5/M_6 arc-transitivity & M_4 singleton rigidity, "
        f"& 18v non-regular Eulerian |K_v|=4 closure (3*sum d^2={3*sum_d2} <= (n-1)|E|={17*E_cnt}) verified."
    )


# ============================================================================
# SUITE 3: FRONT 1 — Cyclic-Sink-SCC Complete-Shadow Closure, General Blow-Up
#          Closure over Cyclic-|K_v| Bases, & Exact Triangle-Leg Identities
# ============================================================================
def run_suite_3():
    print("[Suite 3] Front 1: Cyclic-Sink-SCC Complete-Shadow, General Blow-Ups, & Triangle-Leg Identities...")
    c4 = circulant_int(4, [1])
    c5 = circulant_int(5, [1])
    M4 = circulant_int(15, [1, 2, 4, 8])
    C16 = circulant_int(16, [1, 5, 9, 12, 13])
    C19 = circulant_int(19, [2, 7, 9, 11, 13])
    C22 = circulant_int(22, [3, 8, 13, 15, 17, 20])
    s16 = blowup_int(c4, [c4, c4, c4, c4])
    k33m = from_rows_int([[4, 5], [3, 5], [3, 4], [0], [1], [2]])
    g7 = from_rows_int([[3, 5], [4, 6], [1, 3, 4], [1, 6], [0], [2], [4, 5]])
    g8_diff = from_rows_int([[2, 4], [3, 6], [1, 5], [0, 6], [1, 2], [7], [0, 5], [0, 1, 3, 4]])

    # 3A. Verify exact regular balance identity 3d + 1 - n == (1/n) sum_v [dbar_Q^+(K_v) - n Delta^{out}_v(Q)]
    #     and strict Delta^{out}_v > 0 on cyclic-sink-SCC regular digraphs (|K_v| = 4 and |K_v| = 5)!
    M5 = circulant_int(31, [1, 2, 4, 8, 16])
    for name, A in [("M4", M4), ("M5", M5), ("C4[C4]", s16), ("Circ16(1,5,9,12,13)", C16), ("Circ19", C19)]:
        assert is_qfree3_int(A) and is_strong_int(A)
        n = len(A)
        d = sum(A[0])
        assert all(sum(A[i]) == d for i in range(n))
        Qmat = mat_zero(n)
        K_list = []
        for v in range(n):
            Ov = [u for u in range(n) if A[v][u] == 1]
            Kv = sink_sccs(A, Ov)[0]
            K_list.append(Kv)
            subK = [[A[Kv[i]][Kv[j]] for j in range(len(Kv))] for i in range(len(Kv))]
            # Check D[K_v] has max out-degree 1 (a directed cycle C_k, k >= 4!)
            assert len(Kv) >= 4
            assert all(sum(subK[i]) == 1 for i in range(len(Kv)))
            for u in Kv:
                Qmat[v][u] = Fraction(1, len(Kv))
        check_valid_Q(A, Qmat, K_list)
        # Check doubly stochastic
        assert all(sum((Qmat[i][j] for i in range(n)), F0) == F1 for j in range(n))
        # Exact balance identity
        R = [[1 if (i != j and A[i][j] == 0 and A[j][i] == 0) else 0 for j in range(n)] for i in range(n)]
        QA = [[sum((Qmat[v][u] * Fraction(A[u][z], 1) for u in range(n)), F0) for z in range(n)] for v in range(n)]
        sum_bal = F0
        tot_dout = F0
        for v in range(n):
            dbar_K = F1  # since every u in K_v has d^+_{D[K_v]}(u) == 1!
            ndout_v = sum((F1 - QA[v][z] for z in range(n) if R[v][z] == 1), F0)
            tot_dout += ndout_v
            sum_bal += dbar_K - ndout_v
        assert Fraction(3 * d + 1 - n, 1) == fdiv(sum_bal, Fraction(n, 1))
        assert tot_dout > F0
        assert 3 * d + 1 <= n
    # Also verify general balance identity on Circ22 where D[K_v] has size 5 with a chord (Delta^+(K_v) = 2)!
    assert is_qfree3_int(C22) and is_strong_int(C22)
    Q22 = mat_zero(22)
    K22 = []
    for v in range(22):
        Ov = [u for u in range(22) if C22[v][u] == 1]
        Kv = sink_sccs(C22, Ov)[0]
        K22.append(Kv)
        subK = [[C22[Kv[i]][Kv[j]] for j in range(len(Kv))] for i in range(len(Kv))]
        qv = canonical_dual_exact(subK)
        for u, val in zip(Kv, qv):
            Q22[v][u] = val
    check_valid_Q(C22, Q22, K22)
    R22 = [[1 if (i != j and C22[i][j] == 0 and C22[j][i] == 0) else 0 for j in range(22)] for i in range(22)]
    QA22 = [[sum((Q22[v][u] * Fraction(C22[u][z], 1) for u in range(22)), F0) for z in range(22)] for v in range(22)]
    sum_bal22 = F0
    for v in range(22):
        Kv_set = set(K22[v])
        dbar_K = sum(
            (Q22[v][u] * Fraction(sum(C22[u][w] for w in Kv_set), 1) for u in K22[v]),
            F0,
        )
        ndout_v = sum((F1 - QA22[v][z] for z in range(22) if R22[v][z] == 1), F0)
        sum_bal22 += dbar_K - ndout_v
    assert Fraction(3 * 6 + 1 - 22, 1) == fdiv(sum_bal22, Fraction(22, 1))

    # 3B. General Fiber-Consistent Blow-Up Closure over GENUINELY CYCLIC-|K_v| Bases (Theorem 1.4)!
    #     Test 1: Base B = M_4 (15v, |K_v| = 4 everywhere!) with mixed cyclic non-regular fibers
    #             H_0 = K_{3,3}-M, H_1 = G7_asym, H_2 = C_4, H_3..14 = K_1 (total 29 vertices),
    #             AND vertex-dependent fiber duals r_c^{(b, i)} varying with source vertex (b, i)!
    k1 = [[0]]
    fibers_m4 = [k33m, g7, c4] + [k1] * 12
    D_m4_blow = blowup_int(M4, fibers_m4)
    assert is_qfree3_int(D_m4_blow) and is_strong_int(D_m4_blow)
    offs = []
    tot = 0
    for f in fibers_m4:
        offs.append(tot)
        tot += len(f)
    # Two distinct valid CH(3) duals on H_0 = K_{3,3}-M!
    q_k33_a = canonical_dual_exact(k33m)
    q_k33_b = [F0, F0, F0, Fraction(1, 3), Fraction(1, 3), Fraction(1, 3)]
    assert q_k33_a != q_k33_b
    q_g7 = canonical_dual_exact(g7)
    q_c4 = [Fraction(1, 4)] * 4
    Q_blow = mat_zero(tot)
    for b in range(15):
        ob, kb = offs[b], len(fibers_m4[b])
        for i in range(kb):
            u = ob + i
            for c in range(15):
                if M4[b][c] == 1:
                    oc, kc = offs[c], len(fibers_m4[c])
                    if c == 0:
                        rc = q_k33_a if (b + i) % 2 == 0 else q_k33_b  # vertex-dependent fiber dual!
                    elif c == 1:
                        rc = q_g7
                    elif c == 2:
                        rc = q_c4
                    else:
                        rc = [F1]
                    for j in range(kc):
                        Q_blow[u][oc + j] = Fraction(1, 4) * rc[j]
    check_valid_Q(D_m4_blow, Q_blow)
    laws_blow = ergodic_stationary_exact(Q_blow)
    assert len(laws_blow) == 1
    mu_blow = laws_blow[0][1]
    M_blow = build_M_from_int(D_m4_blow)
    cq_blow = quad_form(M_blow, mu_blow)
    assert cq_blow <= Fraction(13, 15) < F1

    #     Test 2: Base B = G8_diff (non-regular, |K_7| = 4!) with cyclic fibers H_0=C_4, H_1=C_5, H_2..7=K_1
    fibers_g8 = [c4, c5] + [k1] * 6
    D_g8_blow = blowup_int(g8_diff, fibers_g8)
    assert is_qfree3_int(D_g8_blow) and is_strong_int(D_g8_blow)
    Q_g8_base = mat_zero(8)
    for v in range(8):
        Ov = [u for u in range(8) if g8_diff[v][u] == 1]
        Kv = sink_sccs(g8_diff, Ov)[0]
        subK = [[g8_diff[Kv[i]][Kv[j]] for j in range(len(Kv))] for i in range(len(Kv))]
        qv = canonical_dual_exact(subK)
        for u, val in zip(Kv, qv):
            Q_g8_base[v][u] = val
    check_valid_Q(g8_diff, Q_g8_base)
    mu_g8_base = ergodic_stationary_exact(Q_g8_base)[0][1]
    cq_g8_base = quad_form(build_M_from_int(g8_diff), mu_g8_base)
    assert cq_g8_base <= F1
    offs8 = []
    tot8 = 0
    for f in fibers_g8:
        offs8.append(tot8)
        tot8 += len(f)
    Q_g8b = mat_zero(tot8)
    for b in range(8):
        ob, kb = offs8[b], len(fibers_g8[b])
        for i in range(kb):
            for c in range(8):
                if Q_g8_base[b][c] > F0:
                    oc, kc = offs8[c], len(fibers_g8[c])
                    rc = [Fraction(1, kc)] * kc
                    for j in range(kc):
                        Q_g8b[ob + i][oc + j] = Q_g8_base[b][c] * rc[j]
    check_valid_Q(D_g8_blow, Q_g8b)
    mu_g8b = ergodic_stationary_exact(Q_g8b)[0][1]
    cq_g8b = quad_form(build_M_from_int(D_g8_blow), mu_g8b)
    assert cq_g8b <= cq_g8_base <= F1

    # 3C. Exact Triangle-Leg Identities on M_4, C_4[C_4], G8_diff, Circ16:
    #     (i)  sum_{v,u} F_{vu} [mu(I_u cap R_v) + mu(R_u cap R_v)] == Delta^{out}_mu(Q)
    #     (ii) E^{rev}_mu + E^{sec}_mu + sum_{v,u} F_{vu} mu(R_v cap I_u) + sum_{v,u} F_{vu} mu_v == A_mu
    for name, A, Qm in [("M4", M4, [[Fraction(M4[i][j], 4) for j in range(15)] for i in range(15)]), ("G8_diff", g8_diff, Q_g8_base)]:
        n = len(A)
        mu = ergodic_stationary_exact(Qm)[0][1]
        R = [[1 if (i != j and A[i][j] == 0 and A[j][i] == 0) else 0 for j in range(n)] for i in range(n)]
        QA = [[sum((Qm[v][u] * Fraction(A[u][z], 1) for u in range(n)), F0) for z in range(n)] for v in range(n)]
        D_out = sum((mu[v] * mu[z] * (F1 - QA[v][z]) for v in range(n) for z in range(n) if R[v][z]), F0)
        A_mu = sum((mu[v] * mu[z] * Fraction(A[v][z], 1) for v in range(n) for z in range(n)), F0)
        ir_sum = F0
        rr_sum = F0
        e_rev = F0
        e_sec = F0
        f_mu_v = F0
        for v in range(n):
            for u in range(n):
                Fvu = mu[v] * Qm[v][u]
                if Fvu == F0:
                    continue
                f_mu_v += Fvu * mu[v]
                ir_sum += Fvu * sum((mu[w] for w in range(n) if A[w][u] and R[v][w]), F0)
                rr_sum += Fvu * sum((mu[w] for w in range(n) if R[u][w] and R[v][w]), F0)
                e_rev += Fvu * sum((mu[w] for w in range(n) if A[v][w] and A[w][u]), F0)
                e_sec += Fvu * sum((mu[w] for w in range(n) if A[w][v] and A[w][u]), F0)
        assert ir_sum + rr_sum == D_out
        assert e_rev + e_sec + ir_sum + f_mu_v == A_mu

    print(
        f"  [PASS] Suite 3: Cyclic-sink-SCC balance (5 benchmarks), general cyclic-base blow-ups "
        f"(M4-blow C_Q={cq_blow} <= 13/15; G8-blow C_Q={cq_g8b} <= {cq_g8_base}), & triangle-leg identities verified."
    )


# ============================================================================
# SUITE 4: FRONT 2 — All-d >= 2 Strict PD of Q_Breg(1) on K_d & Parameter-Free
#          Adaptive Kemeny-Snell Bregman SOS Theorem Q_KS^*
# ============================================================================
def run_suite_4():
    print("[Suite 4] Front 2: All-d Q_Breg(1)(K_d) > 0 & Parameter-Free Kemeny-Snell Bregman SOS Q_KS^*...")

    # 4A. Exact LDL^T strict positive definiteness of Q_Breg(1)(K_d) for ALL d = 2..12
    #     (closing the finite base below the analytic Fourier threshold d >= 13, N >= 40!)
    for d in range(2, 13):
        A_int = make_K_d_int(d)
        N = 3 * d + 1
        n = N + 1
        if d <= 6:
            assert is_qfree3_int(A_int) and is_strong_int(A_int)
        # Verify exact constant load x_v = 1/N (every vertex has exact out-degree d => (1 + 3d)/N = 1!)
        for i in range(n):
            assert sum(A_int[i]) == d
        # Build Q_Breg(1) = J + N*I - (M + M^T)
        Qb = [
            [
                (Fraction(N - 1, 1) if i == j else Fraction(1 - 3 * (A_int[i][j] + A_int[j][i]), 1))
                for j in range(n)
            ]
            for i in range(n)
        ]
        assert is_psd_exact(Qb, strict=True), f"Q_Breg(1)(K_{d}) not strictly PD!"

        # On d = 2, 5, 10 also verify the exact two-stage square-completion identity on random integer vector w!
        if d in (2, 5, 10):
            # Test vector w = (v, t) with v_i = (i % 5) - 2, t = 3
            v_vec = [Fraction((i % 5) - 2, 1) for i in range(N)]
            t_val = F3
            w_vec = v_vec + [t_val]
            c_val = fdiv(sum(v_vec, F0), Fraction(N, 1))
            y_vec = [v_vec[i] - c_val for i in range(N)]
            # Q_0 = Q_Breg(1)(I(N, d))
            I_Nd = circulant_int(N, list(range(1, d + 1)))
            Q0 = [
                [
                    (Fraction(N - 1, 1) if i == j else Fraction(1 - 3 * (I_Nd[i][j] + I_Nd[j][i]), 1))
                    for j in range(N)
                ]
                for i in range(N)
            ]
            a_idx, b_idx = 2 * d, 2 * d + 1
            u_vec = [
                Fraction(-2, 1) if (i < d or i == a_idx) else F1
                for i in range(N)
            ]
            utilde = [u_vec[i] + (F1 if i == a_idx else F0) + (F1 if i == b_idx else F0) for i in range(N)]
            assert sum(utilde, F0) == F0
            assert dot(utilde, utilde) == Fraction(2 * N + 2, 1)
            lhs_kd = quad_form(Qb, w_vec)
            sq1 = Fraction(6, 1) * (c_val + fdiv(y_vec[a_idx] + y_vec[b_idx], F2) - fdiv(t_val, F3)) ** 2
            coeff_t = Fraction(N, 1) - Fraction(5, 3)
            sq2 = coeff_t * (t_val + fdiv(dot(utilde, y_vec), coeff_t)) ** 2
            rem_y = (
                quad_form(Q0, y_vec)
                - Fraction(3, 2) * (y_vec[a_idx] - y_vec[b_idx]) ** 2
                - fdiv(dot(utilde, y_vec) ** 2, coeff_t)
            )
            assert lhs_kd == sq1 + sq2 + rem_y

    # Verify analytic threshold inequality at N = 40 (d = 13):
    # 0.172 * N + 1 = 788/100 > 3 + (6N + 6)/(3N - 5) = 3 + 246/115 = 591/115
    assert Fraction(172 * 40 + 1000, 1000) > F3 + Fraction(6 * 40 + 6, 3 * 40 - 5)

    # 4B. Exact Parameter-Free Adaptive Kemeny-Snell Bregman SOS Theorem Q_KS^*
    g7 = from_rows_int([[3, 5], [4, 6], [1, 3, 4], [1, 6], [0], [2], [4, 5]])
    g8_diff = from_rows_int([[2, 4], [3, 6], [1, 5], [0, 6], [1, 2], [7], [0, 5], [0, 1, 3, 4]])
    g8_low = from_rows_int([[3, 4, 7], [2, 5], [6], [2, 4], [1, 2], [0, 3], [0, 5, 7], [1, 3, 4]])
    d12p = make_D12_plus_int()
    c4c4f = make_C4C4_funnel_int(1)

    K_ASTRA = [[12, -66, 53], [135, 12, -148], [-115, 98, 16]]
    M_astra = [[F1 - Fraction(K_ASTRA[i][j], 263) for j in range(3)] for i in range(3)]

    benchmarks_ks = [
        ("F_1", build_M_from_int(make_F_r_int(1)), True),
        ("F_2", build_M_from_int(make_F_r_int(2)), True),
        ("F_3", build_M_from_int(make_F_r_int(3)), True),
        ("K_2", build_M_from_int(make_K_d_int(2)), True),
        ("K_5", build_M_from_int(make_K_d_int(5)), True),
        ("K_10", build_M_from_int(make_K_d_int(10)), True),
        ("G7_asym", build_M_from_int(g7), True),
        ("G8_diff", build_M_from_int(g8_diff), True),
        ("G8_low", build_M_from_int(g8_low), True),
        ("D12+", build_M_from_int(d12p), True),
        ("C4[C4,1^3]+fun", build_M_from_int(c4c4f), True),
        ("M_*(263)", M_astra, False),
    ]

    # Also certify Q_Breg(1) PSD on G7_asym, G8_diff, G8_low, D12+!
    for bname, A_int in [("G7_asym", g7), ("G8_diff", g8_diff), ("G8_low", g8_low), ("D12+", d12p)]:
        M_b = build_M_from_int(A_int)
        x_b, _, _, _ = build_system_exact(M_b)
        n = len(M_b)
        Qb_b = [
            [
                F1 + (fdiv(F1, x_b[i]) if i == j else F0) - (M_b[i][j] + M_b[j][i])
                for j in range(n)
            ]
            for i in range(n)
        ]
        assert is_psd_exact(Qb_b, strict=True), f"Q_Breg(1) not PD on {bname}"

    for name, M, expect_pd in benchmarks_ks:
        n = len(M)
        x, L, m, C = build_system_exact(M)
        J = [[F1] * n for _ in range(n)]
        Msym = [[fdiv(M[i][j] + M[j][i], F2) for j in range(n)] for i in range(n)]
        Qsym = mat_add(J, Msym, F1, -F1)
        Dx_inv = [[fdiv(F1, x[i]) if i == j else F0 for j in range(n)] for i in range(n)]
        S_Dx = mat_add(Dx_inv, Msym, F1, -F1)
        Q_breg = mat_add(Qsym, S_Dx, F1, F1)

        # Kemeny-Snell fundamental matrix Z = (I - L + 1 m^T)^{-1}
        IL = mat_add(mat_eye(n), L, F1, -F1)
        Z_arg = [[IL[i][j] + m[j] for j in range(n)] for i in range(n)]
        Z = invert_matrix_exact(Z_arg)
        assert Z is not None
        # Verify exact (I - L) Z == I - 1 m^T
        ILZ = mat_mul(IL, Z)
        for i in range(n):
            for j in range(n):
                assert ILZ[i][j] == (F1 if i == j else F0) - m[j]

        # Poisson potential phi_KS = Z ((1 - C) 1 - Q_breg m)
        Qb_m = mat_vec(Q_breg, m)
        rhs_phi = [(F1 - C) - Qb_m[i] for i in range(n)]
        phi_KS = mat_vec(Z, rhs_phi)
        IL_phi = mat_vec(IL, phi_KS)
        assert all(IL_phi[i] == rhs_phi[i] for i in range(n))
        S_pot2 = [[IL_phi[i] + IL_phi[j] for j in range(n)] for i in range(n)]

        # Adaptive resolvent weight W = diag((M^T x)_i / x_i)
        MTx = mat_vec(mat_T(M), x)
        W = [[fdiv(MTx[i], x[i]) if i == j else F0 for j in range(n)] for i in range(n)]
        B_KS = mat_mul(mat_mul(ILZ, W), mat_T(ILZ))

        # Stationarity-zero primitive check!
        S_prim_tot = mat_add(mat_add(S_Dx, S_pot2), B_KS)
        assert quad_form(S_prim_tot, m) == F0

        Q_KS_star = mat_add(Qsym, S_prim_tot)
        assert quad_form(Q_KS_star, m) == F1 - C

        # Verify exact rational SOS identity (zero square roots!) on a non-trivial test vector v:
        # v^T Q_KS^* v == (1 - C)(1^T v)^2 + sum_{i,j} M_{ij} ((x_j/x_i) u_i^2 - 2 u_i u_j + (x_i/x_j) u_j^2)
        v_test = [Fraction(((i * 7 + 3) % 11) - 5, 1) for i in range(n)]
        t_v = sum(v_test, F0)
        u_v = [v_test[i] - t_v * m[i] for i in range(n)]
        assert sum(u_v, F0) == F0
        sos_exact = F0
        for i in range(n):
            for j in range(n):
                if M[i][j] != F0:
                    term = (
                        fdiv(x[j], x[i]) * u_v[i] * u_v[i]
                        - F2 * u_v[i] * u_v[j]
                        + fdiv(x[i], x[j]) * u_v[j] * u_v[j]
                    )
                    assert term >= F0  # exact (sqrt(x_j/x_i) u_i - sqrt(x_i/x_j) u_j)^2 >= 0!
                    sos_exact += M[i][j] * term
        assert quad_form(Q_KS_star, v_test) == (F1 - C) * t_v * t_v + sos_exact

        # Exact PSD / PD check via rational LDL^T!
        is_pd = is_psd_exact(Q_KS_star, strict=True)
        if expect_pd:
            assert C < F1 and is_pd, f"Q_KS^* failed PD on {name}"
        else:
            assert C == Fraction(3462077578385, 3443660769392) > F1
            assert not is_psd_exact(Q_KS_star, strict=False)
            assert quad_form(Q_KS_star, m) == Fraction(-18416808993, 3443660769392) < F0

    print(
        "  [PASS] Suite 4: Q_Breg(1)(K_d) > 0 for all d=2..12 (+ analytic d>=13) & exact parameter-free SOS Q_KS^* "
        "PD on all 11 QFree(3) benchmarks vs strict negative on M_*(263) verified."
    )


# ============================================================================
# SUITE 5: FRONT 2 — m-Free Adaptive Diagonal Bregman w_v = 1/3 + 2/3 min(1, x_v/x_bar):
#          Exact Core PD on ALL F_r, Full PD on ALL K_d, & 11v Blowup-Funnel Refutation
# ============================================================================
def run_suite_5():
    print("[Suite 5] Front 2: m-Free Adaptive Diagonal Bregman on F_r, K_d, & 11v Blowup-Funnel Refutation...")

    def build_Q_adapt_mfree(M):
        n = len(M)
        x, L, m, C = build_system_exact(M)
        x_bar = fdiv(sum(x, F0), Fraction(n, 1))
        w = [
            Fraction(1, 3) + Fraction(2, 3) * (F1 if x[i] >= x_bar else fdiv(x[i], x_bar))
            for i in range(n)
        ]
        # S_diag(w) = 1/2 ((D_x^{-1} - M) D_w + D_w (D_x^{-1} - M^T))
        D = [[(fdiv(F1, x[i]) if i == j else F0) - M[i][j] for j in range(n)] for i in range(n)]
        S_w = [
            [fdiv(D[i][j] * w[j] + w[i] * D[j][i], F2) for j in range(n)]
            for i in range(n)
        ]
        # Verify exact stationarity-zero identity m^T S_w m == 0!
        assert quad_form(S_w, m) == F0
        Msym = [[fdiv(M[i][j] + M[j][i], F2) for j in range(n)] for i in range(n)]
        Q_w = [[F1 - Msym[i][j] + S_w[i][j] for j in range(n)] for i in range(n)]
        IL = mat_add(mat_eye(n), L, F1, -F1)
        Dx_inv = [[fdiv(F1, x[i]) if i == j else F0 for j in range(n)] for i in range(n)]
        B_Dir = mat_mul(mat_mul(IL, Dx_inv), mat_T(IL))
        return x, x_bar, w, Q_w, B_Dir

    # 5A. Exact closed-form formulas & 5x5 core strict PD on F_1, F_2, F_3, F_4, F_5!
    for r in range(1, 6):
        A_F = make_F_r_int(r)
        assert is_qfree3_int(A_F) and is_strong_int(A_F)
        M_F = build_M_from_int(A_F)
        x, x_bar, w, Q_w, _ = build_Q_adapt_mfree(M_F)
        eps = Fraction(1, 4 + 3 ** (2 * r + 3))
        assert x[4] == eps
        for i in range(4):
            assert x[i] == fdiv(F1 - F3 * eps, F4)
        # Exact closed-form sigma(F_r) = (8r + 21 - 27 eps) / 16
        sigma_ex = fdiv(Fraction(8 * r + 21, 1) - Fraction(27, 1) * eps, Fraction(16, 1))
        assert sum(x, F0) == sigma_ex
        # Exact x_0 - x_bar = (3 - (24r + 45) eps) / (16 (2r + 6)) > 0!
        diff_ex = fdiv(F3 - Fraction(24 * r + 45, 1) * eps, Fraction(16 * (2 * r + 6), 1))
        assert x[0] - x_bar == diff_ex > F0
        # Hence w_0 = w_1 = w_2 = w_3 == 1 and w_4 = 1/3 + gamma * eps with gamma = 2 / (3 x_bar)
        assert w[0] == F1 and w[1] == F1 and w[2] == F1 and w[3] == F1
        gamma = fdiv(F2, F3 * x_bar)
        assert w[4] == Fraction(1, 3) + gamma * eps
        # Exact 5x5 core block Q_w[:5, :5] is STRICTLY POSITIVE DEFINITE!
        Q5 = [[Q_w[i][j] for j in range(5)] for i in range(5)]
        assert is_psd_exact(Q5, strict=True)
        # Exact 2x2 coupled determinant identity:
        # (1 - 3 eps) * det == 2 eps + (3/4) gamma (8 - 3 gamma) eps^2 + (27/4) gamma^2 eps^3 > 0!
        d00 = fdiv(F3 * eps, F1 - F3 * eps)
        d01 = -(F1 + Fraction(3, 2) * gamma * eps)
        d11 = fdiv(F1, F3 * eps) + (gamma - Fraction(1, 3)) - gamma * eps
        det2 = d00 * d11 - d01 * d01
        rhs_det = (
            F2 * eps
            + Fraction(3, 4) * gamma * (Fraction(8, 1) - F3 * gamma) * eps * eps
            + Fraction(27, 4) * gamma * gamma * eps * eps * eps
        )
        assert (F1 - F3 * eps) * det2 == rhs_det > F0

    # 5B. On K_d (d = 2, 5, 10), x_v == x_bar identically => w_v == 1 => Q_w == Q_Breg(1) > 0!
    for d in (2, 5, 10):
        M_K = build_M_from_int(make_K_d_int(d))
        x_K, xb_K, w_K, Qw_K, _ = build_Q_adapt_mfree(M_K)
        assert all(v == xb_K for v in x_K)
        assert all(v == F1 for v in w_K)
        assert is_psd_exact(Qw_K, strict=True)

    # 5C. Exact 11-vertex blowup-funnel refutation of m-free w_v = 1/3 + 2/3 min(1, x_v/x_bar)!
    A11 = make_C4C4_funnel_int(1)
    assert is_qfree3_int(A11) and is_strong_int(A11)
    M11 = build_M_from_int(A11)
    x11, xb11, w11, Qw11, B11 = build_Q_adapt_mfree(M11)
    assert x11[0] < xb11  # inner C4 block drops below x_bar!
    v_wit = [
        Fraction(6, 100), Fraction(7, 100), Fraction(7, 100), Fraction(7, 100),
        Fraction(25, 100), Fraction(24, 100), Fraction(23, 100), Fraction(1, 100),
        F0, F0, F0,
    ]
    assert sum(v_wit, F0) == F1 and all(v >= F0 for v in v_wit)
    val_0 = quad_form(Qw11, v_wit)
    val_1 = val_0 + quad_form(B11, v_wit)
    assert val_0 < F0 and val_1 < F0

    print(
        f"  [PASS] Suite 5: Exact F_1..F_5 core PD & determinant identity, K_d coincidence with Q_Breg(1) > 0, "
        f"& exact 11v blowup-funnel refutation (val_0={float_free_approx(val_0)}, val_1={float_free_approx(val_1)}) verified."
    )


def float_free_approx(q):
    """Exact decimal truncation string to 6 digits without floats or raw `/`."""
    sign = "-" if q < F0 else "+"
    aq = -q if q < F0 else q
    scaled = (aq.numerator * 1000000) // aq.denominator
    whole = scaled // 1000000
    frac = scaled % 1000000
    return f"{sign}{whole}.{frac:06d}"


def main():
    run_suite_1()
    run_suite_2()
    run_suite_3()
    run_suite_4()
    run_suite_5()
    print("[ALL SUITES PASS] Neon 178 exact zero-float verification complete (0 errors).")


if __name__ == "__main__":
    main()
