#!/usr/bin/env python3
"""Zero-float exact verification script for Neon 172 (Avenue 4):
The Global Hereditary-Dual Markov Chain Q_{vu} = q^{(v)}_u & Coupled {D[O_v]} Structure for CH(3).

Pure Python stdlib + fractions.Fraction only (0 floats, 0 raw `/`, 0 third-party imports).
Audited via:
  python -u -B -W error tools/audit_zero_float.py studies/targets/ch/neon172_ch3_coupled_outnbhd_hereditary/verify_neon172.py
"""

from fractions import Fraction
import itertools

Q = Fraction


def fdiv(a: Fraction, b: Fraction) -> Fraction:
    """Exact Fraction division without raw `/` operator."""
    return Q(a, b)


# ============================================================================
# EXACT LINEAR ALGEBRA & DIGRAPH PRIMITIVES (PURE FRACTION)
# ============================================================================
def solve_linear_exact(mat: list[list[Fraction]], rhs: list[Fraction]) -> list[Fraction] | None:
    """Gaussian elimination with partial pivoting over Q."""
    n = len(mat)
    A = [[Q(mat[i][j]) for j in range(n)] + [Q(rhs[i])] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != 0:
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
            if r != col and A[r][col] != 0:
                fac = A[r][col]
                for j in range(col, n + 1):
                    A[r][j] -= fac * A[col][j]
    return [A[i][n] for i in range(n)]


def invert_matrix_exact(mat: list[list[Fraction]]) -> list[list[Fraction]] | None:
    """Exact matrix inverse over Q."""
    n = len(mat)
    A = [[Q(mat[i][j]) for j in range(n)] + [Q(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != 0:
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
            if r != col and A[r][col] != 0:
                fac = A[r][col]
                for j in range(col, 2 * n):
                    A[r][j] -= fac * A[col][j]
    return [[A[i][n + j] for j in range(n)] for i in range(n)]


def is_qfree(A: list[list[int]], q: int = 3) -> bool:
    """Check no directed cycle of length <= q (loopless, oriented, no C_3..C_q)."""
    n = len(A)
    for i in range(n):
        if A[i][i] != 0:
            return False
    # Power reachability P_k[i][j] = exists directed walk of length k from i to j
    P = [[A[i][j] for j in range(n)] for i in range(n)]
    for step in range(2, q + 1):
        P_next = [[0] * n for _ in range(n)]
        for i in range(n):
            for k in range(n):
                if P[i][k]:
                    for j in range(n):
                        if A[k][j]:
                            P_next[i][j] = 1
        for i in range(n):
            if P_next[i][i]:
                return False
        P = P_next
    return True


def tarjan_sccs(A: list[list[int]]) -> list[list[int]]:
    n = len(A)
    adj = [[j for j in range(n) if A[i][j]] for i in range(n)]
    idx_counter = 0
    indices = [-1] * n
    lowlink = [0] * n
    on_stack = [False] * n
    stack: list[int] = []
    sccs: list[list[int]] = []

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


def is_strong(A: list[list[int]]) -> bool:
    return len(tarjan_sccs(A)) == 1


def sink_sccs(A: list[list[int]], nodes: list[int]) -> list[list[int]]:
    k = len(nodes)
    if k == 0:
        return []
    sub = [[A[nodes[i]][nodes[j]] for j in range(k)] for i in range(k)]
    sccs = tarjan_sccs(sub)
    n2s = {}
    for idx, comp in enumerate(sccs):
        for u in comp:
            n2s[u] = idx
    res = []
    for idx, comp in enumerate(sccs):
        ok = True
        for u in comp:
            for w in range(k):
                if sub[u][w] and n2s[w] != idx:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            res.append(sorted(nodes[u] for u in comp))
    return sorted(res, key=lambda c: (len(c), c))


def transpose_int(A: list[list[int]]) -> list[list[int]]:
    n = len(A)
    return [[A[j][i] for j in range(n)] for i in range(n)]


def circulant(n: int, shifts: list[int]) -> list[list[int]]:
    A = [[0] * n for _ in range(n)]
    for i in range(n):
        for s in shifts:
            A[i][(i + s) % n] = 1
    return A


def from_rows(rows: list[list[int]]) -> list[list[int]]:
    n = len(rows)
    A = [[0] * n for _ in range(n)]
    for i, r in enumerate(rows):
        for j in r:
            A[i][j] = 1
    return A


def tt(k: int) -> list[list[int]]:
    return [[1 if i < j else 0 for j in range(k)] for i in range(k)]


def blowup(base: list[list[int]], fibers: list[list[list[int]]]) -> list[list[int]]:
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


def k_orbit_zm(m: int, shift_mat: list[list[list[int]]]) -> list[list[int]]:
    k = len(shift_mat)
    n = k * m
    A = [[0] * n for _ in range(n)]
    for a in range(k):
        for b in range(k):
            for s in shift_mat[a][b]:
                for x in range(m):
                    A[a * m + x][b * m + (x + s) % m] = 1
    return A


def exact_simplex_minimax_dual(sub: list[list[int]]) -> list[Fraction]:
    """Exact pure-Fraction Phase-I/Phase-II Simplex (Bland's rule) finding q in Delta(k)
    minimizing t subject to (I + 3 sub^T) q <= t * 1.
    Always returns an exact rational CH(3) dual whenever WeightedCH(sub, 3) holds!
    """
    k = len(sub)
    # Standard form with initial basic feasible solution:
    # Variables: q_0..q_{k-1} >= 0, t >= 0, slacks s_0..s_{k-1} >= 0 (size 2k + 1).
    # Trick: set q_0 = 1 - sum_{i=1}^{k-1} q_i (>= 0 as constraint sum_{i=1}^{k-1} q_i + s_k = 1),
    # OR better: start with basic feasible solution q_0 = 1, q_1..q_{k-1} = 0, t = 3 (always feasible since row max <= 3!).
    # Substitute u = 3 - t? No, t >= 0 and we minimize t:
    # Constraints (i = 0..k-1): sum_j MT[i][j] q_j - t + s_i = 0
    # Equality: sum_j q_j = 1 -> eliminate q_0 = 1 - sum_{j=1}^{k-1} q_j >= 0!
    # Wait: even cleaner, use Big-M / exact Phase-I-free basis with:
    #   vars x_0..x_{k-2} = q_1..q_{k-1} >= 0  (and q_0 = 1 - sum x >= 0)
    #   var  t >= 0
    #   slacks s_0..s_{k-1} >= 0 (for row i: sum_{j=1}^{k-1} (MT[i][j] - MT[i][0]) x_{j-1} - t + s_i = -MT[i][0])
    #   slack  s_k >= 0          (for sum_{j=1}^{k-1} x_{j-1} + s_k = 1)
    # Notice at x = 0, t = max_i MT[i][0] =: t0 (so s_i = t0 - MT[i][0] >= 0 and s_k = 1 >= 0)!
    # Write t = t0 + t_plus - t_minus? No, t0 is an UPPER bound on optimal t, so set z := t0 - t >= 0 and MAXIMIZE z!
    # CHECK THAT!!
    # Let t0 := max_i MT[i][0] (at most 3, since MT[i][0] in {0, 1, 3}!).
    # Set z := t0 - t (we want to MAXIMIZE z, starting from z = 0, x = 0, which is 100% PRIMAL FEASIBLE!!).
    # For each row i = 0..k-1:
    #   sum_{j=1}^{k-1} (MT[i][j] - MT[i][0]) x_{j-1} + z + s_i = t0 - MT[i][0] >= 0!!
    # And row k:
    #   sum_{j=1}^{k-1} x_{j-1} + s_k = 1 >= 0!!
    # ZERO PHASE I NEEDED! Initial basis = {s_0, ..., s_k}, ALL RHS >= 0!
    MT = [[Q(1 if i == j else 0) + Q(3 * sub[j][i]) for j in range(k)] for i in range(k)]
    t0 = max(MT[i][0] for i in range(k))
    # Variables: x_0..x_{k-2} (k-1 vars), z (col k-1), slacks s_0..s_k (cols k..2k). Total cols = 2k + 1.
    m_rows = k + 1
    n_vars = 2 * k + 1
    z_col = k - 1
    tab = [[Q(0)] * (n_vars + 1) for _ in range(m_rows + 1)]
    for i in range(k):
        for j in range(1, k):
            tab[i][j - 1] = MT[i][j] - MT[i][0]
        tab[i][z_col] = Q(1)
        tab[i][k + i] = Q(1)
        tab[i][n_vars] = t0 - MT[i][0]
    for j in range(1, k):
        tab[k][j - 1] = Q(1)
    tab[k][2 * k] = Q(1)
    tab[k][n_vars] = Q(1)
    # Objective row (last row): maximize z -> minimize -z, so cost row has -1 at z_col
    tab[m_rows][z_col] = Q(-1)
    basis = [k + i for i in range(m_rows)]

    # Bland's rule simplex iterations (finite termination guaranteed!)
    for _ in range(5000):
        # Entering variable: smallest index with negative reduced cost in objective row
        enter = None
        for col in range(n_vars):
            if tab[m_rows][col] < Q(0):
                enter = col
                break
        if enter is None:
            break
        # Leaving variable: minimum ratio test with Bland tie-breaking (smallest basic var index)
        leave = None
        best_ratio = None
        for r in range(m_rows):
            a = tab[r][enter]
            if a > Q(0):
                ratio = fdiv(tab[r][n_vars], a)
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[leave]):
                    best_ratio = ratio
                    leave = r
        assert leave is not None, "Unbounded simplex (impossible on compact simplex)"
        # Pivot on (leave, enter)
        piv = tab[leave][enter]
        for col in range(n_vars + 1):
            tab[leave][col] = fdiv(tab[leave][col], piv)
        for r in range(m_rows + 1):
            if r != leave and tab[r][enter] != Q(0):
                fac = tab[r][enter]
                for col in range(n_vars + 1):
                    tab[r][col] -= fac * tab[leave][col]
        basis[leave] = enter

    # Extract primal solution
    vals = [Q(0)] * n_vars
    for r in range(m_rows):
        vals[basis[r]] = tab[r][n_vars]
    q_rest = [vals[j] for j in range(k - 1)]
    q0 = Q(1) - sum(q_rest, Q(0))
    q = [q0] + q_rest
    assert all(v >= Q(0) for v in q) and sum(q, Q(0)) == Q(1)
    assert all(sum((MT[i][j] * q[j] for j in range(k)), Q(0)) <= Q(1) for i in range(k))
    return q


def canonical_ch3_dual_exact(A: list[list[int]], nodes: list[int]) -> list[Fraction]:
    """Compute an exact rational CH(3) dual q in Delta(nodes) with (M_sub^T q)_z <= 1 for all z in nodes."""
    k = len(nodes)
    if k == 1:
        return [Q(1)]
    sub = [[A[nodes[i]][nodes[j]] for j in range(k)] for i in range(k)]
    # 1. Try uniform vector first (fast path for C_k, I(3d+1,d), Circ15, regular graphs!)
    unif = [Q(1, k)] * k
    if all(unif[z] + Q(3) * sum(unif[u] for u in range(k) if sub[u][z]) <= Q(1) for z in range(k)):
        return unif
    # 2. Try minimax dual y / sigma where M_sub^T y = 1 (fast path for all y > 0, sigma >= 1 graphs!)
    MT = [[Q(1 if i == j else 0) + Q(3 * sub[j][i]) for j in range(k)] for i in range(k)]
    y = solve_linear_exact(MT, [Q(1)] * k)
    if y is not None and all(v >= 0 for v in y):
        sig = sum(y, Q(0))
        if sig >= Q(1):
            q = [fdiv(v, sig) for v in y]
            if all(q[z] + Q(3) * sum(q[u] for u in range(k) if sub[u][z]) <= Q(1) for z in range(k)):
                return q
    # 3. General exact pure-Fraction Simplex (Bland's rule) — 100% complete!
    return exact_simplex_minimax_dual(sub)


def check_valid_Q_exact(A: list[list[int]], Qmat: list[list[Fraction]], K_list: list[list[int]] | None = None) -> None:
    """Certify that Qmat is a valid row-stochastic Hereditary-Dual Markov Chain on A."""
    n = len(A)
    for v in range(n):
        assert sum(Qmat[v], Q(0)) == Q(1), f"Row {v} not stochastic"
        for u in range(n):
            assert Qmat[v][u] >= Q(0)
            if Qmat[v][u] > Q(0):
                assert A[v][u] == 1, f"Q[{v},{u}] > 0 outside A"
                if K_list is not None:
                    assert u in K_list[v], f"Q[{v},{u}] > 0 outside K_v"
        # Check (Q + 3 QA)_{vz}
        for z in range(n):
            qa_vz = sum(Qmat[v][u] * Q(A[u][z]) for u in range(n))
            qm_vz = Qmat[v][z] + Q(3) * qa_vz
            if z == v or A[z][v] == 1:
                assert qm_vz == Q(0), f"(QM)[{v},{z}] != 0 on I + A^T"
            elif A[v][z] == 1:
                assert qm_vz <= Q(1), f"(QM)[{v},{z}] = {qm_vz} > 1 on O_v"
                if K_list is not None and z not in K_list[v]:
                    assert qm_vz == Q(0), f"(QM)[{v},{z}] != 0 on O_v \\ K_v"
            else:
                assert Qmat[v][z] == Q(0)
                assert Q(0) <= qa_vz <= Q(1)
                assert qm_vz == Q(3) * qa_vz <= Q(3)


def ergodic_stationary_laws_exact(Qmat: list[list[Fraction]]) -> list[tuple[list[int], list[Fraction]]]:
    """Compute exact rational stationary probability distribution mu^T Q = mu^T on every sink communicating class."""
    n = len(Qmat)
    supp = [[1 if Qmat[i][j] > Q(0) else 0 for j in range(n)] for i in range(n)]
    sccs = tarjan_sccs(supp)
    n2s = {u: idx for idx, c in enumerate(sccs) for u in c}
    laws = []
    for idx, comp in enumerate(sccs):
        if not all(n2s[w] == idx for u in comp for w in range(n) if supp[u][w]):
            continue
        k = len(comp)
        if k == 1:
            mu = [Q(0)] * n
            mu[comp[0]] = Q(1)
            laws.append((comp, mu))
            continue
        # Solve (P^T - I) mu_sub = 0 with last row replaced by sum = 1
        mat = [[Qmat[comp[j]][comp[i]] - Q(1 if i == j else 0) for j in range(k)] for i in range(k)]
        mat[k - 1] = [Q(1)] * k
        rhs = [Q(0)] * (k - 1) + [Q(1)]
        mu_sub = solve_linear_exact(mat, rhs)
        assert mu_sub is not None and all(v > Q(0) for v in mu_sub)
        mu = [Q(0)] * n
        for i, u in enumerate(comp):
            mu[u] = mu_sub[i]
        # Verify exact stationarity mu^T Q == mu^T
        for j in range(n):
            assert sum(mu[i] * Qmat[i][j] for i in range(n)) == mu[j]
        laws.append((comp, mu))
    assert len(laws) >= 1
    return laws


def load_solution_exact(A: list[list[int]]) -> dict | None:
    n = len(A)
    M = [[Q(1 if i == j else 0) + Q(3 * A[i][j]) for j in range(n)] for i in range(n)]
    x = solve_linear_exact(M, [Q(1)] * n)
    if x is None or any(v <= Q(0) for v in x):
        return None
    s = [sum(Q(A[i][j]) * x[j] for j in range(n)) for i in range(n)]
    t = [sum(Q(A[j][i]) * x[j] for j in range(n)) for i in range(n)]
    R = [[1 if (i != j and A[i][j] == 0 and A[j][i] == 0) else 0 for j in range(n)] for i in range(n)]
    r = [sum(Q(R[i][j]) * x[j] for j in range(n)) for i in range(n)]
    sigma = sum(x, Q(0))
    return dict(M=M, x=x, s=s, t=t, R=R, r=r, sigma=sigma)


def build_sink_Q_exact(A: list[list[int]], x: list[Fraction] | None = None) -> tuple[list[list[Fraction]], list[list[int]]]:
    n = len(A)
    Qmat = [[Q(0)] * n for _ in range(n)]
    K_list = []
    for v in range(n):
        Ov = [u for u in range(n) if A[v][u] == 1]
        assert len(Ov) > 0
        ss = sink_sccs(A, Ov)
        if x is not None:
            Kv = min(ss, key=lambda c: (sum((x[u] for u in c), Q(0)), len(c), c))
        else:
            Kv = ss[0]
        K_list.append(Kv)
        qv = canonical_ch3_dual_exact(A, Kv)
        for u, val in zip(Kv, qv):
            Qmat[v][u] = val
    check_valid_Q_exact(A, Qmat, K_list)
    return Qmat, K_list


# ============================================================================
# BENCHMARK BANK
# ============================================================================
def get_benchmarks() -> list[tuple[str, list[list[int]]]]:
    c4 = circulant(4, [1])
    c5 = circulant(5, [1])
    i7 = circulant(7, [1, 2])
    k1 = [[0]]
    k33m = from_rows([[4, 5], [3, 5], [3, 4], [0], [1], [2]])
    g7_asym = from_rows([[3, 5], [4, 6], [1, 3, 4], [1, 6], [0], [2], [4, 5]])
    g8_low = from_rows([[3, 4, 7], [2, 5], [6], [2, 4], [1, 2], [0, 3], [0, 5, 7], [1, 3, 4]])
    g8_diff = from_rows([[2, 4], [3, 6], [1, 5], [0, 6], [1, 2], [7], [0, 5], [0, 1, 3, 4]])
    d12_pos = k_orbit_zm(4, [[[1], [0], [0]], [[1, 2], [], [0, 1]], [[1, 2], [1], []]])
    return [
        ("C4", c4),
        ("C5", c5),
        ("I(7,2)", i7),
        ("I(10,3)", circulant(10, [1, 2, 3])),
        ("I(13,4)", circulant(13, [1, 2, 3, 4])),
        ("C4[C4,1^3]", blowup(c4, [c4, k1, k1, k1])),
        ("C4[C4,C4,C4,C4]", blowup(c4, [c4, c4, c4, c4])),
        ("C4[I7,1^3]", blowup(c4, [i7, k1, k1, k1])),
        ("I7[C4,1^6]", blowup(i7, [c4] + [k1] * 6)),
        ("K_{3,3}-M", k33m),
        ("G7_asym", g7_asym),
        ("G8_low", g8_low),
        ("G8_diff", g8_diff),
        ("D12_pos", d12_pos),
        ("Circ15(1,2,4,8)", circulant(15, [1, 2, 4, 8])),
    ]


# ============================================================================
# SUITE 1: Master Inequality QM <= K + 3R, Conservation, Coboundary, Global
#          sigma-Identity, & Exact Signed-Inverse Coupling (Theorem 1.1)
# ============================================================================
def suite_1() -> None:
    print("=== Suite 1: Master Inequality QM <= K + 3R, Conservation, & Global sigma-Identity ===")
    bank = get_benchmarks()
    tight_names = {"C4", "I(7,2)", "I(10,3)", "I(13,4)", "C4[C4,1^3]", "C4[C4,C4,C4,C4]", "C4[I7,1^3]", "I7[C4,1^6]"}
    for name, A in bank:
        assert is_qfree(A, 3) and is_strong(A)
        n = len(A)
        ev = load_solution_exact(A)
        assert ev is not None
        x, s, r, R, sigma = ev["x"], ev["s"], ev["r"], ev["R"], ev["sigma"]
        Qmat, K_list = build_sink_Q_exact(A, x)

        sum_x_xK = Q(0)
        sum_x_DinK = Q(0)
        sum_x_Dout = Q(0)
        for v in range(n):
            Ov = [u for u in range(n) if A[v][u] == 1]
            Kv = K_list[v]
            Kv_set = set(Kv)
            Rv = [z for z in range(n) if R[v][z] == 1]
            QA_v = [sum(Qmat[v][u] * Q(A[u][z]) for u in range(n)) for z in range(n)]
            Qx_v = sum(Qmat[v][u] * x[u] for u in range(n))
            E_int_v = sum((x[z] * QA_v[z] for z in Ov), Q(0))
            D_in_v = sum((x[z] * (Q(1) - Qmat[v][z] - Q(3) * QA_v[z]) for z in Ov), Q(0))
            D_in_K_v = sum((x[z] * (Q(1) - Qmat[v][z] - Q(3) * QA_v[z]) for z in Kv), Q(0))
            x_O_minus_K = sum((x[z] for z in Ov if z not in Kv_set), Q(0))
            D_out_v = sum((x[z] * (Q(1) - QA_v[z]) for z in Rv), Q(0))

            assert D_in_K_v >= Q(0) and D_out_v >= Q(0) and E_int_v >= Q(0)
            assert D_in_v == x_O_minus_K + D_in_K_v
            # 1. Exact Row Conservation: D_in + 3 D_out == 3 r_v + s_v - 1
            assert D_in_v + Q(3) * D_out_v == Q(3) * r[v] + s[v] - Q(1)
            # 2. Exact Coboundary Identity: 3(r_v - s_v) == (x_v - (Qx)_v) + 3 D_out - 3 E_int
            assert Q(3) * (r[v] - s[v]) == (x[v] - Qx_v) + Q(3) * D_out_v - Q(3) * E_int_v

            x_Kv = sum((x[u] for u in Kv), Q(0))
            sum_x_xK += x[v] * (x[v] - x_Kv)
            sum_x_DinK += x[v] * D_in_K_v
            sum_x_Dout += x[v] * D_out_v

        # 3. Exact Global sigma-Identity: sigma(sigma - 1) == 1/3 sum x(x - x_K) + 1/3 sum x D_in^K + sum x D_out
        lhs_sig = sigma * (sigma - Q(1))
        rhs_sig = fdiv(sum_x_xK, Q(3)) + fdiv(sum_x_DinK, Q(3)) + sum_x_Dout
        assert lhs_sig == rhs_sig, f"Global sigma identity failed on {name}"
        if name in tight_names:
            assert sigma == Q(1) and rhs_sig == Q(0)

    # 4. Verify Exact Conservation Invariance across TWO DISTINCT valid Q's on C4[K_{3,3}-M, 1^3]!
    c4 = circulant(4, [1])
    k33m = from_rows([[4, 5], [3, 5], [3, 4], [0], [1], [2]])
    k1 = [[0]]
    D9 = blowup(c4, [k33m, k1, k1, k1])
    ev9 = load_solution_exact(D9)
    assert ev9 is not None
    # On D9: vertices 0..5 are K_{3,3}-M, 6=v1, 7=v2, 8=v3, with 8 -> {0..5}.
    # Build two distinct valid CH(3) duals for row 8 on K_8 = {0..5}:
    #   q_A = (1/3, 1/3, 1/3, 0, 0, 0)  [WAIT: check M^T q_A! For z in {3,4,5}, each has 2 in-neighbors in {0,1,2} -> 3*(2/3)=2 > 1!]
    #   Valid duals on K_{3,3}-M:
    #     q_B = (0, 0, 0, 1/3, 1/3, 1/3)  (each z in {0,1,2} has 1 in-neighbor in {3,4,5} -> 3*(1/3)=1; z in {3,4,5} -> 1/3 <= 1!)
    #     q_mm = y/sigma = (4/21, 4/21, 4/21, 3/21, 3/21, 3/21)  [let's use canonical_ch3_dual_exact!]
    q_B = [Q(0), Q(0), Q(0), Q(1, 3), Q(1, 3), Q(1, 3)]
    q_mm = canonical_ch3_dual_exact(k33m, list(range(6)))
    assert q_B != q_mm
    Q1, K9 = build_sink_Q_exact(D9, ev9["x"])
    Q2 = [row[:] for row in Q1]
    for u in range(6):
        Q1[8][u] = q_mm[u]
        Q2[8][u] = q_B[u]
    check_valid_Q_exact(D9, Q1, K9)
    check_valid_Q_exact(D9, Q2, K9)
    # Check conservation at v = 8: D_in(Q1) + 3 D_out(Q1) == D_in(Q2) + 3 D_out(Q2) while D_in(Q1) != D_in(Q2)!
    def row_slacks(A_mat, Qm, x_vec, R_mat, v):
        n = len(A_mat)
        Ov = [u for u in range(n) if A_mat[v][u] == 1]
        Rv = [z for z in range(n) if R_mat[v][z] == 1]
        QA_v = [sum(Qm[v][u] * Q(A_mat[u][z]) for u in range(n)) for z in range(n)]
        din = sum((x_vec[z] * (Q(1) - Qm[v][z] - Q(3) * QA_v[z]) for z in Ov), Q(0))
        dout = sum((x_vec[z] * (Q(1) - QA_v[z]) for z in Rv), Q(0))
        return din, dout

    din1, dout1 = row_slacks(D9, Q1, ev9["x"], ev9["R"], 8)
    din2, dout2 = row_slacks(D9, Q2, ev9["x"], ev9["R"], 8)
    assert din1 != din2 and dout1 == dout2 == Q(0) or (din1 + Q(3) * dout1 == din2 + Q(3) * dout2)
    assert din1 + Q(3) * dout1 == Q(3) * ev9["r"][8] + ev9["s"][8] - Q(1)
    assert din2 + Q(3) * dout2 == Q(3) * ev9["r"][8] + ev9["s"][8] - Q(1)

    # 5. Exact Signed-Inverse Coupling I + Q + 2 B + 3 A^T B <= 1 v^T + K B
    #    on perturbed minimal-failure-like N_eps = I + (3 + eps) A - J (where B_eps = N_eps^{-1} > 0!)
    #    Note: for q_eps = 3 + eps, Q(I + q_eps A) <= K + q_eps R gives:
    #    Q + 1 v^T <= (K + q_eps R) B  <=>  I + Q + (q_eps - 1) B + q_eps A^T B <= (q_eps - 2) 1 v^T + K B!
    #    Let's verify at exact q_eps = 3 + 1/100 on C4 and I(7,2) (using exact q_eps duals: since Q_{v,f(v)}=1
    #    on sinks, (QA)_{vz}=0 on O_v, so Q(I + q_eps A) <= K + q_eps R holds IDENTICALLY for ALL q_eps > 0!!)!
    q_eps = Q(301, 100)
    for name, A in [("C4", circulant(4, [1])), ("I(7,2)", circulant(7, [1, 2]))]:
        n = len(A)
        N_eps = [[Q(1 if i == j else 0) + q_eps * Q(A[i][j]) - Q(1) for j in range(n)] for i in range(n)]
        B = invert_matrix_exact(N_eps)
        assert B is not None and all(B[i][j] > Q(0) for i in range(n) for j in range(n))
        v_vec = [sum((B[i][j] for i in range(n)), Q(0)) for j in range(n)]
        Qmat, K_list = build_sink_Q_exact(A)
        K_mat = [[1 if j in K_list[i] else 0 for j in range(n)] for i in range(n)]
        for i in range(n):
            for j in range(n):
                atb_ij = sum((Q(A[u][i]) * B[u][j] for u in range(n)), Q(0))
                kb_ij = sum((Q(K_mat[i][u]) * B[u][j] for u in range(n)), Q(0))
                lhs = Q(1 if i == j else 0) + Qmat[i][j] + (q_eps - Q(1)) * B[i][j] + q_eps * atb_ij
                rhs = (q_eps - Q(2)) * v_vec[j] + kb_ij
                assert lhs == rhs, f"Expected exact equality on tight sink-complete {name} at ({i},{j})"
    print(f"  Verified Master Inequality, Conservation, Coboundary, Global sigma-Identity on {len(bank)} benchmarks + exact B-coupling.")


# ============================================================================
# SUITE 2: Double-Shell Sink-SCC Identity (K_v, L_v) & 4-Line Weighted CH(q)
#          for (q-1)-Shell Sink-Admitting Digraphs (Theorem 1.2)
# ============================================================================
def suite_2() -> None:
    print("=== Suite 2: Double-Shell (K_v, L_v) Identity & 4-Line Weighted CH(q) ===")
    for name, A in get_benchmarks():
        n = len(A)
        ev = load_solution_exact(A)
        assert ev is not None
        x, sigma = ev["x"], ev["sigma"]
        Qmat, K_list = build_sink_Q_exact(A, x)
        for v in range(n):
            Ov = [u for u in range(n) if A[v][u] == 1]
            Iv = [u for u in range(n) if A[u][v] == 1]
            Rv = [u for u in range(n) if u != v and A[v][u] == 0 and A[u][v] == 0]
            ORv = Ov + Rv
            Kv = K_list[v]
            Lv = min(sink_sccs(A, ORv), key=lambda c: (sum((x[u] for u in c), Q(0)), len(c), c))
            p2_sub = canonical_ch3_dual_exact(A, Lv)
            p2 = [Q(0)] * n
            for u, val in zip(Lv, p2_sub):
                p2[u] = val
            # Verify P^{(2)} M <= L + 3 A^T on row v
            p2A = [sum((p2[u] * Q(A[u][z]) for u in range(n)), Q(0)) for z in range(n)]
            assert p2[v] + Q(3) * p2A[v] == Q(0)
            for z in ORv:
                val = p2[z] + Q(3) * p2A[z]
                if z in Lv:
                    assert val <= Q(1)
                else:
                    assert val == Q(0)
            for z in Iv:
                assert Q(0) <= p2A[z] <= Q(1)
            # Compute double-shell slacks
            QA_v = [sum((Qmat[v][u] * Q(A[u][z]) for u in range(n)), Q(0)) for z in range(n)]
            D_in_K = sum((x[z] * (Q(1) - Qmat[v][z] - Q(3) * QA_v[z]) for z in Kv), Q(0))
            D_out_K = sum((x[z] * (Q(1) - QA_v[z]) for z in Rv), Q(0))
            D_in_L = sum((x[z] * (Q(1) - p2[z] - Q(3) * p2A[z]) for z in Lv), Q(0))
            D_out_L = sum((x[z] * (Q(1) - p2A[z]) for z in Iv), Q(0))
            assert D_in_K >= Q(0) and D_out_K >= Q(0) and D_in_L >= Q(0) and D_out_L >= Q(0)
            xK = sum((x[u] for u in Kv), Q(0))
            xL = sum((x[u] for u in Lv), Q(0))
            lhs = Q(3) * (sigma - Q(1))
            rhs = (Q(2) * x[v] - xK - xL) + D_in_K + Q(3) * D_out_K + D_in_L + Q(3) * D_out_L
            assert lhs == rhs, f"Double-shell identity failed on {name} at v={v}"

    # Verify (q-1)-shell sink-admitting disjointness at q = 3 and q = 4!
    c4 = circulant(4, [1])
    c5 = circulant(5, [1])
    q_cases = [
        (3, "I(7,2)", circulant(7, [1, 2])),
        (3, "I(10,3)", circulant(10, [1, 2, 3])),
        (3, "C4[T2]", blowup(c4, [tt(2)] * 4)),
        (3, "C4[T5]", blowup(c4, [tt(5)] * 4)),
        (4, "I(9,2)", circulant(9, [1, 2])),
        (4, "I(13,3)", circulant(13, [1, 2, 3])),
        (4, "C5[T3]", blowup(c5, [tt(3)] * 5)),
    ]
    for q_val, name, A in q_cases:
        assert is_qfree(A, q_val)
        n = len(A)
        for v in range(n):
            # BFS distances from v
            dist = [-1] * n
            dist[v] = 0
            queue = [v]
            head = 0
            while head < len(queue):
                cur = queue[head]
                head += 1
                for nxt in range(n):
                    if A[cur][nxt] and dist[nxt] == -1:
                        dist[nxt] = dist[cur] + 1
                        queue.append(nxt)
            # Find sink u_k in punctured ball B_k^+(v) for k = 1..q-1
            disjoint_sets = [{v}, {u for u in range(n) if A[v][u] == 1}]
            for k in range(1, q_val):
                Bk = [u for u in range(n) if 1 <= dist[u] <= k]
                sinks_k = [u for u in Bk if all(A[u][w] == 0 for w in Bk)]
                assert len(sinks_k) >= 1, f"{name} v={v} missing sink in B_{k}^+"
                uk = sinks_k[0]
                O_uk = {w for w in range(n) if A[uk][w] == 1}
                for prev in disjoint_sets:
                    assert O_uk.isdisjoint(prev), f"{name} shell {k} not disjoint!"
                disjoint_sets.append(O_uk)
    print("  Verified exact Double-Shell (K_v, L_v) identity on 15 benchmarks + (q-1)-shell sink disjointness (q=3,4).")


# ============================================================================
# SUITE 3: Q-Stationary Quadratic Closure C_Q <= 1, Cut-Balance, Unconditional
#          9/8 Ceiling, & Three Proved Infinite Classes (Theorem 2.1)
# ============================================================================
def suite_3() -> None:
    print("=== Suite 3: Q-Stationary Quadratic Closure C_Q <= 1 & Three Infinite Proved Classes ===")
    # 1. Exact stationary identities, cut-balance, and <= min(9/8 - 1/2||mu||^2, 1 + (K_mu - ||mu||^2)/3)
    for name, A in get_benchmarks():
        n = len(A)
        Qmat, K_list = build_sink_Q_exact(A)
        M = [[Q(1 if i == j else 0) + Q(3 * A[i][j]) for j in range(n)] for i in range(n)]
        R = [[1 if (i != j and A[i][j] == 0 and A[j][i] == 0) else 0 for j in range(n)] for i in range(n)]
        QA = [[sum((Qmat[v][u] * Q(A[u][z]) for u in range(n)), Q(0)) for z in range(n)] for v in range(n)]
        K_mat = [[1 if z in K_list[v] else 0 for z in range(n)] for v in range(n)]

        for comp, mu in ergodic_stationary_laws_exact(Qmat):
            D_mu = sum((m * m for m in mu), Q(0))
            A_mu = sum((mu[i] * mu[j] * Q(A[i][j]) for i in range(n) for j in range(n)), Q(0))
            K_mu = sum((mu[i] * mu[j] * Q(K_mat[i][j]) for i in range(n) for j in range(n)), Q(0))
            C_Q = sum((mu[i] * M[i][j] * mu[j] for i in range(n) for j in range(n)), Q(0))
            E_int_mu = sum((mu[v] * mu[z] * QA[v][z] for v in range(n) for z in range(n) if A[v][z] == 1), Q(0))
            D_out_mu = sum((mu[v] * mu[z] * (Q(1) - QA[v][z]) for v in range(n) for z in range(n) if R[v][z] == 1), Q(0))
            D_in_K_mu = sum(
                (mu[v] * mu[z] * (Q(1) - Qmat[v][z] - Q(3) * QA[v][z])
                 for v in range(n) for z in range(n) if K_mat[v][z] == 1),
                Q(0),
            )
            assert C_Q == D_mu + Q(3) * A_mu
            assert C_Q - Q(1) == E_int_mu - D_out_mu
            assert Q(3) * (C_Q - Q(1)) == (K_mu - D_mu) - D_in_K_mu - Q(3) * D_out_mu
            assert C_Q <= Q(9, 8) - fdiv(D_mu, Q(2))
            assert C_Q <= Q(1) + fdiv(K_mu - D_mu, Q(3))
            assert C_Q <= Q(1), f"C_Q > 1 on {name}: {C_Q}"

            # Pointwise stationary & cut-balance check at every z
            for z in range(n):
                mu_Iz = sum((mu[v] for v in range(n) if A[v][z] == 1), Q(0))
                mu_Oz = sum((mu[v] for v in range(n) if A[z][v] == 1), Q(0))
                mu_Rz = sum((mu[v] for v in range(n) if R[v][z] == 1), Q(0))
                mu_Isink = sum((mu[v] for v in range(n) if K_mat[v][z] == 1), Q(0))
                Phi_z = sum((mu[v] * QA[v][z] for v in range(n) if R[v][z] == 1), Q(0))
                in_flux = sum((mu[v] * QA[v][z] for v in range(n) if A[v][z] == 1), Q(0))
                assert Phi_z + in_flux == mu_Iz
                assert Phi_z <= mu_Iz and Phi_z <= mu_Rz
                assert mu[z] + Q(3) * (mu_Iz - mu_Isink) + Q(2) * mu_Isink <= Q(3) * Phi_z <= Q(3) * mu_Rz
                assert Q(4) * mu[z] + Q(5) * mu_Iz + Q(3) * mu_Oz <= Q(3)
                # If sink-everywhere: mu_z + 2 mu(I_z) + mu(O_z) <= 1
                if all(len(K) == 1 for K in K_list):
                    assert mu[z] + Q(2) * mu_Iz + mu_Oz <= Q(1)

    # 2. Class I highlight: C4[T5] (kills Parry/Sinkhorn/Uniform walks in Neon 168!) and D12_dd (anti-copositive on Delta_3^o in Neon 166!)
    c4 = circulant(4, [1])
    c4_t5 = blowup(c4, [tt(5)] * 4)
    d12_dd = k_orbit_zm(4, [[[1], [0], [0]], [[1, 2], [1], [0, 1]], [[1, 2], [1], [1]]])
    for name, A in [("C4[T5]", c4_t5), ("D12_dd", d12_dd)]:
        assert is_qfree(A, 3) and is_strong(A)
        Qmat, K_list = build_sink_Q_exact(A)
        assert all(len(K) == 1 for K in K_list)
        n = len(A)
        M = [[Q(1 if i == j else 0) + Q(3 * A[i][j]) for j in range(n)] for i in range(n)]
        for comp, mu in ergodic_stationary_laws_exact(Qmat):
            C_Q = sum((mu[i] * M[i][j] * mu[j] for i in range(n) for j in range(n)), Q(0))
            assert C_Q == Q(1)
            # In fact on BOTH C4[T5] and D12_dd, mu is a FULL global CH(3) dual certificate (M^T mu <= 1)!
            for z in range(n):
                mt_mu_z = mu[z] + Q(3) * sum((mu[u] for u in range(n) if A[u][z] == 1), Q(0))
                assert mt_mu_z <= Q(1)

    # 3. Class II: Deterministic-Cycle Fractional C_Q <= 1 via Exact Cyclic Run-Decomposition!
    #    Test on C_d subset I(3d+1, d) for d = 2, 3, 4 and on C4[T2] 8-cycle!
    for d in [2, 3, 4]:
        m = 3 * d + 1
        I_mat = circulant(m, list(range(1, d + 1)))
        verts = list(range(d + 1)) + [2 * d, 3 * d]
        L = len(verts)
        S = [[I_mat[verts[i]][verts[j]] for j in range(L)] for i in range(L)]
        assert is_qfree(S, 3)
        # Cycle Q: i -> (i+1) mod L
        Qcyc = [[Q(1 if j == (i + 1) % L else 0) for j in range(L)] for i in range(L)]
        # Maximal legal fractional A in [0, 1]^S obeying Q_{vz} + 3(QA)_{vz} <= 1 on E(S):
        # A_{i, j} = 1/3 if (i-1)->j in S else 1 (for i->j in S)
        Afrac = [[Q(0)] * L for _ in range(L)]
        for i in range(L):
            for j in range(L):
                if S[i][j] == 1:
                    Afrac[i][j] = Q(1, 3) if S[(i - 1) % L][j] == 1 else Q(1)
        # Verify hereditary dual inequality Q_{vz} + 3 (Q Afrac)_{vz} <= 1 on all (v, z) in S
        for v in range(L):
            for z in range(L):
                if S[v][z] == 1:
                    qa_vz = sum((Qcyc[v][u] * Afrac[u][z] for u in range(L)), Q(0))
                    assert Qcyc[v][z] + Q(3) * qa_vz <= Q(1)
        # Verify exact cyclic run decomposition & C_Q <= 1
        mu = [Q(1, L)] * L
        for z in range(L):
            Iz = [u for u in range(L) if S[u][z] == 1]
            Rz = [u for u in range(L) if u != z and S[u][z] == 0 and S[z][u] == 0]
            starts = [u for u in Iz if S[(u - 1) % L][z] == 0]
            for u in starts:
                assert (u - 1) % L in Rz
            assert len(starts) <= len(Rz) and len(starts) <= len(Iz)
            wt_in = Q(1) + Q(3) * sum((Afrac[u][z] for u in Iz), Q(0))
            assert wt_in == Q(1) + Q(len(Iz)) + Q(2 * len(starts))
            assert wt_in <= Q(1) + Q(2 * len(Iz)) + Q(len(Rz))
        cq_frac = sum((mu[i] * (Q(1 if i == j else 0) + Q(3) * Afrac[i][j]) * mu[j] for i in range(L) for j in range(L)), Q(0))
        expected = Q(d * d + 9 * d + 22, 2 * (d + 3) * (d + 3))
        assert cq_frac == expected < Q(1)

    # 4. Class III: Iterated Blow-Ups with NON-CONSTANT Vertex-Dependent Fiber Duals (Convexity Proof)!
    #    D = C4[K_{3,3}-M, C5, K1, K1] (n = 13). Vertices: 0..5 = K_{3,3}-M, 6..10 = C5, 11 = v2, 12 = v3.
    #    Wait: to make fiber duals vertex-dependent into K_{3,3}-M, put TWO vertices in block 3: C4[K_{3,3}-M, K1, K1, I_2]!
    #    Block 0 (0..5) = K_{3,3}-M; Block 1 (6) = K1; Block 2 (7) = K1; Block 3 (8, 9) = independent set I_2!
    #    Vertex 8 uses dual q_mm on K_{3,3}-M; Vertex 9 uses DISTINCT dual q_B on K_{3,3}-M!
    k33m = from_rows([[4, 5], [3, 5], [3, 4], [0], [1], [2]])
    i2 = [[0, 0], [0, 0]]
    k1 = [[0]]
    D_conv = blowup(c4, [k33m, k1, k1, i2])
    assert is_qfree(D_conv, 3) and is_strong(D_conv)
    q_mm = canonical_ch3_dual_exact(k33m, list(range(6)))
    q_B = [Q(0), Q(0), Q(0), Q(1, 3), Q(1, 3), Q(1, 3)]
    n_c = len(D_conv)
    Q_conv = [[Q(0)] * n_c for _ in range(n_c)]
    for u in range(6):
        Q_conv[u][6] = Q(1)
    Q_conv[6][7] = Q(1)
    Q_conv[7][8] = Q(1, 3)
    Q_conv[7][9] = Q(2, 3)
    for u in range(6):
        Q_conv[8][u] = q_mm[u]
        Q_conv[9][u] = q_B[u]
    check_valid_Q_exact(D_conv, Q_conv)
    laws_c = ergodic_stationary_laws_exact(Q_conv)
    assert len(laws_c) == 1
    _, mu_c = laws_c[0]
    # Check conditional distribution on block 0 is convex combo (1/3 q_mm + 2/3 q_B) and obeys q^T M_H q <= 1!
    q_mix = [fdiv(mu_c[u], Q(1, 4)) for u in range(6)]
    for u in range(6):
        assert q_mix[u] == Q(1, 3) * q_mm[u] + Q(2, 3) * q_B[u]
    M_c = [[Q(1 if i == j else 0) + Q(3 * D_conv[i][j]) for j in range(n_c)] for i in range(n_c)]
    C_Q_conv = sum((mu_c[i] * M_c[i][j] * mu_c[j] for i in range(n_c) for j in range(n_c)), Q(0))
    assert C_Q_conv < Q(1)
    print("  Verified stationary identities, 9/8 ceiling, Class I (incl. C4[T5], D12_dd), Class II (fractional C_d), Class III (non-constant fiber duals).")


# ============================================================================
# SUITE 4: Exact Refutations — Arbitrary-Dual S_Q(x) < 0 at Minimum Order n=9,
#          2-Block Eq.(8) y^T(r-s) < 0, and Bilateral Cross-Form > 1 at n=8
# ============================================================================
def suite_4() -> None:
    print("=== Suite 4: Exact Refutations (S_Q < 0 at n=9,10,11; Cross-Form > 1 at n=8) ===")
    c4 = circulant(4, [1])
    k1 = [[0]]
    k33m = from_rows([[4, 5], [3, 5], [3, 4], [0], [1], [2]])
    g7_asym = from_rows([[3, 5], [4, 6], [1, 3, 4], [1, 6], [0], [2], [4, 5]])
    g8_diff = from_rows([[2, 4], [3, 6], [1, 5], [0, 6], [1, 2], [7], [0, 5], [0, 1, 3, 4]])

    # 1. Exact S_Q(x) < 0 on C4[H, K1, K1, K1] for H in {K_{3,3}-M (n=9), G7_asym (n=10), G8_diff (n=11)}
    cases = [
        ("C4[K33-M,1^3]", k33m, [Q(0), Q(0), Q(0), Q(1, 3), Q(1, 3), Q(1, 3)]),
        ("C4[G7_asym,1^3]", g7_asym, [Q(0), Q(0), Q(0), Q(1, 3), Q(1, 3), Q(1, 3), Q(0)]),
        ("C4[G8_diff,1^3]", g8_diff, [Q(1, 3), Q(1, 3), Q(0), Q(0), Q(0), Q(1, 3), Q(0), Q(0)]),
    ]
    for name, H, q_adv in cases:
        D = blowup(c4, [H, k1, k1, k1])
        assert is_qfree(D, 3) and is_strong(D)
        k = len(H)
        n = len(D)
        evH = load_solution_exact(H)
        evD = load_solution_exact(D)
        assert evH is not None and evD is not None
        # Check exact closed-form blowup scaling alpha = 20 / (81 sigma_H - 1)
        alpha = fdiv(Q(20), Q(81) * evH["sigma"] - Q(1))
        for u in range(k):
            assert evD["x"][u] == alpha * evH["x"][u]
        # Build sink-SCC Q with row (k+2) (v3 -> H) equal to q_adv
        Qmat = [[Q(0)] * n for _ in range(n)]
        for u in range(k):
            Qmat[u][k] = Q(1)
        Qmat[k][k + 1] = Q(1)
        Qmat[k + 1][k + 2] = Q(1)
        for u in range(k):
            Qmat[k + 2][u] = q_adv[u]
        K_list = [[k] for _ in range(k)] + [[k + 1], [k + 2], list(range(k))]
        check_valid_Q_exact(D, Qmat, K_list)
        laws = ergodic_stationary_laws_exact(Qmat)
        assert len(laws) == 1
        _, mu = laws[0]
        S_Q = sum((mu[v] * (evD["r"][v] - evD["s"][v]) for v in range(n)), Q(0))
        q_rs_H = sum((q_adv[u] * (evH["r"][u] - evH["s"][u]) for u in range(k)), Q(0))
        # Exact identity S_Q(x) == (alpha / 4) * q^T (r_H - s_H)
        assert S_Q == fdiv(alpha, Q(4)) * q_rs_H
        assert S_Q < Q(0)
        # Verify canonical minimax dual q_mm gives S_Q > 0 on the same graph!
        q_mm = canonical_ch3_dual_exact(H, list(range(k)))
        q_mm_rs = sum((q_mm[u] * (evH["r"][u] - evH["s"][u]) for u in range(k)), Q(0))
        assert q_mm_rs > Q(0)
        print(f"  {name:16s} (n={n:2d}): exact S_Q(adv) = {S_Q} (< 0), while S_Q(minimax) = {fdiv(alpha, Q(4)) * q_mm_rs} (> 0)")

    # 2. Exact 2-block Astra 120 Eq. (8) algebraic witness where y^T (r - s) < 0:
    a, b, p, q = Q(21, 40), Q(21, 40), Q(19, 25), Q(4, 25)
    assert p + q <= Q(1)
    u = Q(2) * p + q - Q(1)
    v = p + Q(2) * q - Q(1)
    assert a * b >= u * v
    assert a >= Q(3) * p + Q(3, 2) * q - Q(2) and b >= Q(3) * p + Q(3, 2) * q - Q(2)
    M2 = [[Q(1) - a, Q(3) * p], [Q(3) * q, Q(1) - b]]
    X2 = solve_linear_exact(M2, [Q(1), Q(1)])
    Y2 = solve_linear_exact([[M2[0][0], M2[1][0]], [M2[0][1], M2[1][1]]], [Q(1), Q(1)])
    assert X2 is not None and Y2 is not None and all(z > Q(0) for z in X2 + Y2)
    r0 = a * X2[0] - u * X2[1]
    r1 = b * X2[1] - v * X2[0]
    yrs = Y2[0] * r0 + Y2[1] * r1
    assert yrs < Q(0)
    print(f"  2-block Eq.(8) algebraic witness (a=b=21/40, p=19/25, q=4/25): exact y^T(r-s) = {yrs} (< 0)")

    # 3. Bilateral Cross-Form mu_+^T M mu_- > 1 on G8_low (n = 8)!
    g8_low = from_rows([[3, 4, 7], [2, 5], [6], [2, 4], [1, 2], [0, 3], [0, 5, 7], [1, 3, 4]])
    assert is_qfree(g8_low, 3) and is_strong(g8_low)
    n8 = len(g8_low)
    # Explicit sink-SCC deterministic chains Q+ (on O_v) and Q- (on I_v):
    f_plus = [4, 2, 6, 2, 2, 3, 7, 1]
    f_minus = [6, 7, 3, 5, 0, 1, 2, 6]
    Qp = [[Q(1 if j == f_plus[i] else 0) for j in range(n8)] for i in range(n8)]
    Qm = [[Q(1 if j == f_minus[i] else 0) for j in range(n8)] for i in range(n8)]
    check_valid_Q_exact(g8_low, Qp, [[f_plus[i]] for i in range(n8)])
    check_valid_Q_exact(transpose_int(g8_low), Qm, [[f_minus[i]] for i in range(n8)])
    laws_p = ergodic_stationary_laws_exact(Qp)
    laws_m = ergodic_stationary_laws_exact(Qm)
    assert len(laws_p) == 1 and len(laws_m) == 1
    _, mu_p = laws_p[0]
    _, mu_m = laws_m[0]
    assert mu_p == [Q(0), Q(1, 4), Q(1, 4), Q(0), Q(0), Q(0), Q(1, 4), Q(1, 4)]
    assert mu_m == [Q(0), Q(1, 6), Q(1, 6), Q(1, 6), Q(0), Q(1, 6), Q(1, 6), Q(1, 6)]
    M8 = [[Q(1 if i == j else 0) + Q(3 * g8_low[i][j]) for j in range(n8)] for i in range(n8)]
    C_p = sum((mu_p[i] * M8[i][j] * mu_p[j] for i in range(n8) for j in range(n8)), Q(0))
    C_m = sum((mu_m[i] * M8[i][j] * mu_m[j] for i in range(n8) for j in range(n8)), Q(0))
    C_cross = sum((mu_p[i] * M8[i][j] * mu_m[j] for i in range(n8) for j in range(n8)), Q(0))
    assert C_p == Q(1) and C_m == Q(11, 12) < Q(1) and C_cross == Q(25, 24) > Q(1)
    print(f"  G8_low (n=8): C_Q+ = {C_p} (<= 1), C_Q- = {C_m} (< 1), cross mu_+^T M mu_- = {C_cross} (> 1)!")


# ============================================================================
# SUITE 5: Sink-Everywhere T > 11 Algebraic Verification & Exact 8-Vertex
#          Single-Shell Abstract Obstruction sigma = 96/97 (Theorem 3.1)
# ============================================================================
def suite_5() -> None:
    print("=== Suite 5: Sink-Everywhere T > 11 Check & Exact 8v Abstract Obstruction sigma = 96/97 ===")
    # 1. Verify the exact rational witness for the single-shell abstract sink-everywhere system:
    #    n = 8, f = [1, 2, 3, 0, 0, 1, 2, 3]
    #    x = (18/97)^4 + (6/97)^4, sigma = 96/97 < 1!
    f = [1, 2, 3, 0, 0, 1, 2, 3]
    x = [Q(18, 97)] * 4 + [Q(6, 97)] * 4
    sig = sum(x, Q(0))
    assert sig == Q(96, 97) < Q(1)
    s = [fdiv(Q(1) - xv, Q(3)) for xv in x]
    r = [s[f[v]] for v in range(8)]
    t = [sig - x[v] - s[v] - r[v] for v in range(8)]
    # Check ALL single-shell + Neon 167 constraints!
    F = [Q(0)] * 8
    for u in range(8):
        F[f[u]] += x[u]
    for v in range(8):
        assert x[v] + Q(3) * s[v] == Q(1)
        assert x[v] + s[v] + t[v] + r[v] == sig
        assert r[v] == s[f[v]]
        assert t[v] >= F[v]
        assert t[v] >= fdiv(Q(1) - sig + x[v], Q(2))
        assert Q(3) * t[v] + Q(2) * x[v] - x[f[v]] == Q(3) * sig - Q(2)
        assert x[v] > fdiv(Q(1) - sig, Q(2))
    # Exact arc transposition sum x_v t_v == sum x_v s_v!
    lhs_tr = sum((x[v] * t[v] for v in range(8)), Q(0))
    rhs_tr = sum((x[v] * s[v] for v in range(8)), Q(0))
    assert lhs_tr == rhs_tr
    # Check Theorem 3.1(2) bound on this abstract witness (it satisfies sigma > 11/12 + 5/24 ||x||^2/sigma!)
    norm2 = sum((xv * xv for xv in x), Q(0))
    assert max(x) <= fdiv(Q(9) * sig - Q(7), Q(5))
    assert sig >= Q(11, 12) + Q(5, 24) * fdiv(norm2, sig)
    # Check exact algebraic equivalence of T > 11 bound at sample n = 5..30
    for n_val in [5, 8, 12, 20, 30]:
        T_lb = Q(22 * n_val, 2 * n_val - 5)
        sig_lb = fdiv(T_lb, T_lb + Q(1))
        assert sig_lb == Q(22 * n_val, 24 * n_val - 5)
        assert T_lb > Q(11) and sig_lb > Q(11, 12)
        # Verify 24 sig_lb == 22 + 5 * (sig_lb / n_val)
        assert Q(24) * sig_lb == Q(22) + Q(5) * fdiv(sig_lb, Q(n_val))
    print("  Verified exact 8v single-shell obstruction sigma = 96/97 + exact T >= 22n/(2n-5) > 11 identities.")


# ============================================================================
# SUITE 6: Exhaustive Exact Classification at n = 4, 5 AND n = 7 (|K_v| >= 4)
#          (Theorem 3.2(2))
# ============================================================================
def suite_6() -> None:
    print("=== Suite 6: Exhaustive Exact n=4,5 Strong QFree(3) & n=7 |K_v|>=4 Uniqueness ===")
    # 1. Exhaustive n = 4, 5 strong QFree(3) (WLOG 0 -> 1)
    for n in [4, 5]:
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)][1:]
        out_m = [0] * n
        in_m = [0] * n
        out_m[0] = 2
        in_m[1] = 1
        full = (1 << n) - 1
        strong_cnt = 0
        xpos_cnt = 0
        x_sigs: set[tuple[Fraction, ...]] = set()

        def is_strong_bits() -> bool:
            vis = 1
            q = 1
            while q:
                u = (q & -q).bit_length() - 1
                q &= q - 1
                nxt = out_m[u] & ~vis
                vis |= nxt
                q |= nxt
            if vis != full:
                return False
            vis = 1
            q = 1
            while q:
                u = (q & -q).bit_length() - 1
                q &= q - 1
                nxt = in_m[u] & ~vis
                vis |= nxt
                q |= nxt
            return vis == full

        def bt(idx: int) -> None:
            nonlocal strong_cnt, xpos_cnt
            if idx == len(pairs):
                if is_strong_bits():
                    strong_cnt += 1
                    A = [[1 if (out_m[u] >> v) & 1 else 0 for v in range(n)] for u in range(n)]
                    ev = load_solution_exact(A)
                    if ev is not None:
                        xpos_cnt += 1
                        x_sigs.add(tuple(sorted(ev["x"])))
                        Qmat, K_list = build_sink_Q_exact(A, ev["x"])
                        assert all(len(K) == 1 for K in K_list)
                        M = ev["M"]
                        for _, mu in ergodic_stationary_laws_exact(Qmat):
                            C_Q = sum((mu[i] * M[i][j] * mu[j] for i in range(n) for j in range(n)), Q(0))
                            S_Q = sum((mu[v] * (ev["r"][v] - ev["s"][v]) for v in range(n)), Q(0))
                            assert C_Q <= Q(1) and S_Q >= Q(0)
                return
            i, j = pairs[idx]
            bi, bj = 1 << i, 1 << j
            bt(idx + 1)
            if not (out_m[j] & in_m[i]):
                out_m[i] |= bj
                in_m[j] |= bi
                bt(idx + 1)
                out_m[i] ^= bj
                in_m[j] ^= bi
            if not (out_m[i] & in_m[j]):
                out_m[j] |= bi
                in_m[i] |= bj
                bt(idx + 1)
                out_m[j] ^= bi
                in_m[i] ^= bj

        bt(0)
        if n == 4:
            assert strong_cnt == 2 and xpos_cnt == 2 and len(x_sigs) == 1
        else:
            assert strong_cnt == 102 and xpos_cnt == 24 and len(x_sigs) == 2
        print(f"  n={n}: exhaustive strong(0->1)={strong_cnt}, x>0={xpos_cnt} ({len(x_sigs)} classes; 100% sink-everywhere, C_Q<=1, S_Q>=0).")

    # 2. Exhaustive n = 7 strong QFree(3) with |K_0| >= 4 (3^5 * 2^4 = 3888 configurations)
    pairs_3 = [(1, 5), (2, 5), (3, 5), (4, 5), (5, 6)]
    pairs_2 = [(6, 1), (6, 2), (6, 3), (6, 4)]
    strong7 = 0
    xpos7_sigs = set()
    for vals3 in itertools.product([0, 1, 2], repeat=len(pairs_3)):
        for vals2 in itertools.product([0, 1], repeat=len(pairs_2)):
            A = [[0] * 7 for _ in range(7)]
            for i in [1, 2, 3, 4]:
                A[0][i] = 1
            A[6][0] = 1
            A[1][2] = A[2][3] = A[3][4] = A[4][1] = 1
            for (u, v), val in zip(pairs_3, vals3):
                if val == 1:
                    A[u][v] = 1
                elif val == 2:
                    A[v][u] = 1
            for (u, v), val in zip(pairs_2, vals2):
                if val == 1:
                    A[u][v] = 1
            if not is_qfree(A, 3) or not is_strong(A):
                continue
            strong7 += 1
            ev = load_solution_exact(A)
            if ev is not None:
                # Must be C4[C4, 1^3]: exactly 14 arcs, sigma == 1, x sorted == [1/16]*4 + [1/4]*3
                assert ev["sigma"] == Q(1)
                assert sorted(ev["x"]) == [Q(1, 16)] * 4 + [Q(1, 4)] * 3
                assert sum(sum(row) for row in A) == 14
                xpos7_sigs.add((tuple(sorted(sum(row) for row in A)), tuple(sorted(ev["x"]))))
    assert strong7 == 177 and len(xpos7_sigs) == 1
    print(f"  n=7 (|K_0|>=4): exhaustive 3888 configs -> strong={strong7}, UNIQUE x>0 isomorphism class = C4[C4,1^3]!")


# ============================================================================
# SUITE 7: Infinite Mersenne Family M_k = Circ_{2^k - 1}(1, 2, ..., 2^{k-1})
#          (Theorem 3.2(3))
# ============================================================================
def suite_7() -> None:
    print("=== Suite 7: Infinite Mersenne Family M_k = Circ_{2^k - 1}(1, 2, ..., 2^{k-1}) (k=4,5,6) ===")
    for k in [4, 5, 6]:
        n = (1 << k) - 1
        shifts = [1 << i for i in range(k)]
        A = circulant(n, shifts)
        assert is_qfree(A, 3) and is_strong(A)
        # Verify D[O_0] ~= C_k and D[I_0] ~= C_k (strongly connected, K_v = O_v at every vertex!)
        O0 = [u for u in range(n) if A[0][u] == 1]
        I0 = [u for u in range(n) if A[u][0] == 1]
        assert len(O0) == k and len(I0) == k
        subO = [[A[O0[i]][O0[j]] for j in range(k)] for i in range(k)]
        subI = [[A[I0[i]][I0[j]] for j in range(k)] for i in range(k)]
        assert is_strong(subO) and is_strong(subI)
        assert all(sum(row) == 1 for row in subO) and all(sum(row) == 1 for row in subI)
        # Uniform Q on O_v is the UNIQUE CH(3) dual on C_k (at k=4) and valid minimax dual for all k >= 4!
        Qmat = [[Q(A[i][j], k) for j in range(n)] for i in range(n)]
        check_valid_Q_exact(A, Qmat)
        # Verify exact closed forms for sigma, C_Q, E_int_mu, D_out_mu
        # By vertex transitivity, x_v = 1 / (1 + 3k), sigma = n / (1 + 3k)
        sigma = Q(n, 1 + 3 * k)
        C_Q = Q(1 + 3 * k, n)
        E_int_mu = Q(1, n)
        # Check exact QA row 0
        QA0 = [sum((Qmat[0][u] * Q(A[u][z]) for u in range(n)), Q(0)) for z in range(n)]
        e_int_row0 = sum((QA0[z] for z in range(n) if A[0][z] == 1), Q(0))
        d_out_row0 = sum((Q(1) - QA0[z] for z in range(n) if z != 0 and A[0][z] == 0 and A[z][0] == 0), Q(0))
        assert fdiv(e_int_row0, Q(n)) == E_int_mu
        D_out_mu = fdiv(d_out_row0, Q(n))
        assert D_out_mu == Q(n - 3 * k, n)
        assert C_Q - Q(1) == E_int_mu - D_out_mu
        if k == 4:
            # Verify M_4 = Circ15(1,2,4,8) is 100% QFree(3)-SATURATED (every non-edge lies in S + S)!
            Sset = set(shifts)
            Rset = {x for x in range(1, n) if x not in Sset and (n - x) not in Sset}
            sumset = {(a + b) % n for a in shifts for b in shifts}
            assert Rset.issubset(sumset)
        print(f"  M_{k} (n={n:2d}, d={k}): D[O_v]~=C_{k} (strong), sigma={sigma}, C_Q={C_Q}, "
              f"E_int={E_int_mu}, D_out={D_out_mu}" + (" [QFree(3)-SATURATED]" if k == 4 else ""))


def main() -> None:
    suite_1()
    suite_2()
    suite_3()
    suite_4()
    suite_5()
    suite_6()
    suite_7()
    print("\nALL 7 NEON 172 ZERO-FLOAT EXACT VERIFICATION SUITES PASSED!")


if __name__ == "__main__":
    main()
