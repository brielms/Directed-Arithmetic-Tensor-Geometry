#!/usr/bin/env python3
"""Exact Zero-Float Verification Suite for Neon 174 (Lead 2):
Strongly Polynomial LP / Tropical Linear Feasibility / Mean-Payoff Potentials /
Rotated-SOC Perspective Certificates (Family 380) + Global Beigel-Tarui Truncation
deployed live on DATG Core, BT(k=4), and CH(3).

Audited by:
  python -u -B -W error tools/audit_zero_float.py studies/core/neon174_splp_tropical_potentials_certificates/verify_neon174.py

Strict zero-float, zero raw `/`, pure-stdlib (`fractions.Fraction`), deterministic.
"""

from collections import deque
from fractions import Fraction
from itertools import product
from math import comb, gcd, lcm
import sys

Q = Fraction


# ============================================================================
# Exact Rational & Integer Utilities (Zero Floats, Zero Raw `/`)
# ============================================================================

def fdiv(a: Fraction, b: Fraction) -> Fraction:
    """Exact rational division without raw `/` AST operator."""
    if b == 0:
        raise ZeroDivisionError("fdiv by zero")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def dec_str(q: Fraction, digits: int = 6) -> str:
    """Pure-integer fixed-point decimal formatter (zero floats, zero `/`)."""
    neg = q < 0
    a = -q if neg else q
    scale = 10 ** digits
    scaled = (a.numerator * scale + (a.denominator // 2)) // a.denominator
    ip, fp = divmod(scaled, scale)
    sign = "-" if neg else ""
    return f"{sign}{ip}.{fp:0{digits}d}"


def round_nearest_int(q: Fraction) -> int:
    """Exact zero-float nearest-integer rounding (half up)."""
    return (2 * q.numerator + q.denominator) // (2 * q.denominator)


def dot_q(u: list[Fraction], v: list[Fraction]) -> Fraction:
    return sum((a * b for a, b in zip(u, v)), Q(0))


def solve_linear(A: list[list[Fraction]], b: list[Fraction]) -> list[Fraction] | None:
    """Exact rational Gaussian elimination with independent residual check."""
    n = len(b)
    aug = [list(A[i]) + [b[i]] for i in range(n)]
    for col in range(n):
        piv = next((r for r in range(col, n) if aug[r][col] != 0), None)
        if piv is None:
            return None
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        inv_pv = fdiv(Q(1), aug[col][col])
        aug[col] = [v * inv_pv for v in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][j] - fac * aug[col][j] for j in range(n + 1)]
    sol = [aug[i][n] for i in range(n)]
    for i in range(n):
        assert sum((A[i][j] * sol[j] for j in range(n)), Q(0)) == b[i]
    return sol


def invert_matrix(A: list[list[Fraction]]) -> list[list[Fraction]] | None:
    """Exact rational matrix inverse certified by A * B = I and B * A = I."""
    n = len(A)
    cols = []
    for c in range(n):
        col = solve_linear(A, [Q(1) if i == c else Q(0) for i in range(n)])
        if col is None:
            return None
        cols.append(col)
    inv = [[cols[j][i] for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(n):
            t = Q(1) if i == j else Q(0)
            assert sum((A[i][k] * inv[k][j] for k in range(n)), Q(0)) == t
            assert sum((inv[i][k] * A[k][j] for k in range(n)), Q(0)) == t
    return inv


def clear_to_primitive_int(v: list[Fraction]) -> list[int]:
    """Scale rational vector by positive LCM and divide by GCD to get primitive integers."""
    cd = 1
    for x in v:
        cd = lcm(cd, x.denominator)
    vi = [(x * cd).numerator for x in v]
    g = 0
    for x in vi:
        g = gcd(g, abs(x))
    if g == 0:
        return vi
    return [x // g for x in vi]


# ============================================================================
# Core Engine 1: Exact Karp Cycle-Mean & Two-Sided Tropical Linear Feasibility
#                (Family 380 §9.3, Thm 11, Corollary 12)
# ============================================================================

def bellman_ford_check(n: int, edges: list[tuple[int, int, Fraction]]):
    """Exact Bellman-Ford check: returns (True, d, None) with d[v] <= d[u] + w on all arcs
    if no negative cycle exists; else (False, None, neg_cycle).
    """
    d = [Q(0)] * n
    parent = [-1] * n
    parent_edge: list[tuple[int, int, Fraction] | None] = [None] * n
    last_upd = -1
    for _ in range(n):
        last_upd = -1
        for u, v, w in edges:
            if d[u] + w < d[v]:
                d[v] = d[u] + w
                parent[v] = u
                parent_edge[v] = (u, v, w)
                last_upd = v
        if last_upd == -1:
            for u, v, w in edges:
                assert d[v] <= d[u] + w
            return True, d, None
    cur = last_upd
    for _ in range(n):
        cur = parent[cur]
    cyc = []
    start = cur
    while True:
        e = parent_edge[cur]
        assert e is not None
        cyc.append(e)
        cur = e[0]
        if cur == start:
            break
    cyc.reverse()
    assert sum((e[2] for e in cyc), Q(0)) < 0
    return False, None, cyc


def karp_max_cycle_mean_and_potential(
    n: int, edges: list[tuple[int, int, Fraction]]
) -> tuple[Fraction | None, list[Fraction]]:
    """Exact Karp maximum cycle mean mu_max and potential p satisfying:
      - If acyclic: returns (None, p) with w(u, v) + p[v] - p[u] <= -1 on all arcs.
      - Else: returns (mu_max, p) with w(u, v) + p[v] - p[u] <= mu_max on all arcs.
    """
    if not edges:
        return None, [Q(0)] * n
    F: list[list[Fraction | None]] = [[None] * n for _ in range(n + 1)]
    for v in range(n):
        F[0][v] = Q(0)
    for k in range(1, n + 1):
        for u, v, w in edges:
            fu = F[k - 1][u]
            if fu is not None:
                cand = fu + w
                fv = F[k][v]
                if fv is None or cand > fv:
                    F[k][v] = cand
    mu_max: Fraction | None = None
    for v in range(n):
        fnv = F[n][v]
        if fnv is None:
            continue
        min_r: Fraction | None = None
        for k in range(n):
            fkv = F[k][v]
            if fkv is not None:
                r = fdiv(fnv - fkv, Q(n - k))
                if min_r is None or r < min_r:
                    min_r = r
        if min_r is not None:
            if mu_max is None or min_r > mu_max:
                mu_max = min_r
    if mu_max is None:
        shifted = [(u, v, Q(-1) - w) for u, v, w in edges]
        ok, d, _ = bellman_ford_check(n, shifted)
        assert ok and d is not None
        for u, v, w in edges:
            assert w + d[v] - d[u] <= Q(-1)
        return None, d
    shifted = [(u, v, mu_max - w) for u, v, w in edges]
    ok, d, _ = bellman_ford_check(n, shifted)
    assert ok and d is not None
    for u, v, w in edges:
        assert w + d[v] - d[u] <= mu_max
    return mu_max, d


def solve_tropical_linear_feasibility(
    n: int,
    rows: list[tuple[list[tuple[int, Fraction]], list[tuple[int, Fraction]]]],
):
    r"""Exact Corollary 12 two-sided tropical linear feasibility solver via deterministic MPG.
    Solves: max_{(i, a) in lhs_r} (a + x_i) <= max_{(j, b) in rhs_r} (b + x_j) for all r.
    Returns (S_max, x_sol, max_policy, dual_cert, g_val) where:
      - S_max is the maximum simultaneously finite coordinate set;
      - x_sol is an independently certified rational solution finite on S_max and None on U_max;
      - dual_cert = (U_max, tau_min, p_map, eps_dual) is an independently certified 5-line
        kernel dual proving x_i = -inf for all i in U_max = [n] \ S_max in EVERY solution.
    """
    m = len(rows)
    min_moves: list[list[tuple[int, Fraction]]] = [[] for _ in range(n)]
    max_moves: list[list[tuple[int, Fraction]]] = [[] for _ in range(m)]
    for r, (lhs, rhs) in enumerate(rows):
        for i, a in lhs:
            min_moves[i].append((r, -a))
        for j, b in rhs:
            max_moves[r].append((j, b))

    N_tot = n + m
    adj: list[list[tuple[int, Fraction]]] = [[] for _ in range(N_tot)]
    owner = [0] * N_tot
    for i in range(n):
        owner[i] = 0
        if min_moves[i]:
            for r, w in min_moves[i]:
                adj[i].append((n + r, w))
        else:
            adj[i].append((i, Q(0)))
    for r in range(m):
        owner[n + r] = 1
        if max_moves[r]:
            for j, w in max_moves[r]:
                adj[n + r].append((j, w))
        else:
            adj[n + r].append((n + r, Q(-1)))

    def eval_min_mdp(sigma: dict[int, tuple[int, Fraction]]):
        tau = [adj[s][0] if owner[s] == 0 else sigma[s] for s in range(N_tot)]
        while True:
            g: list[Fraction] = [Q(0)] * N_tot
            h: list[Fraction] = [Q(0)] * N_tot
            st = [0] * N_tot
            for s0 in range(N_tot):
                if st[s0] == 2:
                    continue
                path = []
                pos = {}
                cur = s0
                while st[cur] == 0:
                    pos[cur] = len(path)
                    path.append(cur)
                    st[cur] = 1
                    cur = tau[cur][0]
                if st[cur] == 1:
                    cyc = path[pos[cur]:]
                    cw = sum((tau[u][1] for u in cyc), Q(0))
                    cm = fdiv(cw, Q(len(cyc)))
                    anc = min(range(len(cyc)), key=lambda idx: cyc[idx])
                    cyc_ord = cyc[anc:] + cyc[:anc]
                    g[cyc_ord[0]] = cm
                    h[cyc_ord[0]] = Q(0)
                    for k in range(len(cyc_ord) - 1):
                        u = cyc_ord[k]
                        nxt = cyc_ord[k + 1]
                        g[nxt] = cm
                        h[nxt] = h[u] - tau[u][1] + cm
                    for u in reversed(path[:pos[cur]]):
                        nxt, w = tau[u]
                        g[u] = g[nxt]
                        h[u] = w - g[u] + h[nxt]
                else:
                    for u in reversed(path):
                        nxt, w = tau[u]
                        g[u] = g[nxt]
                        h[u] = w - g[u] + h[nxt]
                for u in path:
                    st[u] = 2

            improved = False
            for u in range(n):
                cn, cw = tau[u]
                best = (g[cn], cw - g[cn] + h[cn])
                best_act = None
                for v, w in adj[u]:
                    cand = (g[v], w - g[v] + h[v])
                    if cand < best:
                        best = cand
                        best_act = (v, w)
                if best_act is not None:
                    tau[u] = best_act
                    improved = True
            if not improved:
                return g, h, tau

    sigma = {n + r: adj[n + r][0] for r in range(m)}
    while True:
        g, h, tau = eval_min_mdp(sigma)
        improved = False
        for r in range(m):
            u = n + r
            cn, cw = sigma[u]
            best = (g[cn], cw - g[cn] + h[cn])
            best_act = None
            for v, w in adj[u]:
                cand = (g[v], w - g[v] + h[v])
                if cand > best:
                    best = cand
                    best_act = (v, w)
            if best_act is not None:
                sigma[u] = best_act
                improved = True
        if not improved:
            break

    # Independent 2-player optimality verification!
    for u in range(n):
        for v, w in adj[u]:
            assert g[u] <= g[v]
            if g[u] == g[v]:
                assert h[u] <= w - g[u] + h[v]
    for r in range(m):
        u = n + r
        for v, w in adj[u]:
            assert g[u] >= g[v]
            if g[u] == g[v]:
                assert h[u] >= w - g[u] + h[v]

    S_max = sorted(i for i in range(n) if g[i] >= 0)
    U_max = sorted(i for i in range(n) if g[i] < 0)

    # 1. Primal solution x_sol on S_max via Corollary 12 shortest-walk DP under Max policy sigma
    x_sol: list[Fraction | None] = [None] * n
    if S_max:
        s_idx = {v: k for k, v in enumerate(S_max)}
        edges_S = []
        for i in S_max:
            for r, w1 in min_moves[i]:
                j, w2 = sigma[n + r]
                assert j in s_idx
                edges_S.append((s_idx[i], s_idx[j], w1 + w2))
        kS = len(S_max)
        d_walk = [Q(0)] * kS
        for _ in range(kS):
            changed = False
            for u, v, w in edges_S:
                if w + d_walk[v] < d_walk[u]:
                    d_walk[u] = w + d_walk[v]
                    changed = True
            if not changed:
                break
        for u, v, w in edges_S:
            assert d_walk[u] <= w + d_walk[v]
        for k, i in enumerate(S_max):
            x_sol[i] = d_walk[k]

    # Independently verify EVERY tropical inequality on x_sol!
    for lhs, rhs in rows:
        lhs_vals = [a + x_sol[i] for i, a in lhs if x_sol[i] is not None]
        rhs_vals = [b + x_sol[j] for j, b in rhs if x_sol[j] is not None]
        if lhs_vals:
            assert rhs_vals
            assert max(lhs_vals) <= max(rhs_vals)

    # 2. Dual kernel certificate (U_max, tau_min, p_map, eps_dual) on U_max
    dual_cert = None
    if U_max:
        u_idx = {v: k for k, v in enumerate(U_max)}
        tau_min: dict[int, int] = {}
        edges_U = []
        for i in U_max:
            r_state, w1 = tau[i]
            assert r_state >= n
            r = r_state - n
            tau_min[i] = r
            for j, w2 in max_moves[r]:
                assert j in u_idx
                edges_U.append((u_idx[i], u_idx[j], w1 + w2))
        mu_max, p_u = karp_max_cycle_mean_and_potential(len(U_max), edges_U)
        eps_dual = Q(1) if mu_max is None else -mu_max
        assert eps_dual > 0
        p_map = {U_max[k]: p_u[k] for k in range(len(U_max))}
        # Independently verify the 5-line kernel dual certificate!
        for i in U_max:
            r = tau_min[i]
            a_ri = dict(rows[r][0])[i]
            for j, b_rj in rows[r][1]:
                assert j in p_map
                assert b_rj - a_ri + p_map[j] - p_map[i] <= -eps_dual
        dual_cert = (U_max, tau_min, p_map, eps_dual)

    return S_max, x_sol, sigma, dual_cert, g


# ============================================================================
# Core Engine 2: Exact Rational LDL^T Congruence, Monotone LCP / Convex QP,
#                & Separation-Oracle Simplex
# ============================================================================

def exact_ldlt_psd_cert(G: list[list[Fraction]]):
    """Exact rational pivoted congruence P G P^T = L diag(d) L^T (d >= 0, zero square roots!)."""
    n = len(G)
    for i in range(n):
        for j in range(n):
            assert G[i][j] == G[j][i]
    A = [[G[i][j] for j in range(n)] for i in range(n)]
    perm = list(range(n))
    L = [[Q(1) if i == j else Q(0) for j in range(n)] for i in range(n)]
    d = [Q(0)] * n
    for k in range(n):
        piv = max(range(k, n), key=lambda p: A[p][p])
        if A[piv][piv] < 0:
            return False, None, None, None
        if A[piv][piv] == 0:
            for i in range(k, n):
                for j in range(k, n):
                    if A[i][j] != 0:
                        return False, None, None, None
            break
        if piv != k:
            perm[k], perm[piv] = perm[piv], perm[k]
            A[k], A[piv] = A[piv], A[k]
            for r in range(n):
                A[r][k], A[r][piv] = A[r][piv], A[r][k]
            for j in range(k):
                L[k][j], L[piv][j] = L[piv][j], L[k][j]
        dk = A[k][k]
        d[k] = dk
        inv_dk = fdiv(Q(1), dk)
        for i in range(k + 1, n):
            L[i][k] = A[i][k] * inv_dk
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = A[i][j] - L[i][k] * dk * L[j][k]
    for i in range(n):
        for j in range(n):
            recon = sum((L[i][k] * d[k] * L[j][k] for k in range(n)), Q(0))
            assert recon == G[perm[i]][perm[j]]
    assert all(v >= 0 for v in d)
    return True, L, d, perm


def solve_nonneg_qp_exact(G: list[list[Fraction]], c: list[Fraction]):
    """Exact rational active-set solver for Monotone LCP / Convex QP:
        minimize (1/2) z^T G z + c^T z  subject to  z >= 0  (G symmetric PSD).
    Certifies exact KKT (z >= 0, w = Gz + c >= 0, z^T w = 0) and exact LDL^T PSD!
    """
    n = len(c)
    ok_psd, _, _, _ = exact_ldlt_psd_cert(G)
    assert ok_psd
    z = [Q(0)] * n
    free: set[int] = set()
    for _ in range(3000):
        grad = [sum((G[i][j] * z[j] for j in range(n)), Q(0)) + c[i] for i in range(n)]
        F_list = sorted(free)
        if F_list:
            k = len(F_list)
            G_FF = [[G[F_list[a]][F_list[b]] for b in range(k)] for a in range(k)]
            rhs_F = [-grad[F_list[a]] for a in range(k)]
            p_F = solve_linear(G_FF, rhs_F)
            if p_F is None:
                aug = [list(G_FF[a]) + [rhs_F[a]] for a in range(k)]
                piv_cols = []
                row = 0
                for col in range(k):
                    piv = next((r for r in range(row, k) if aug[r][col] != 0), None)
                    if piv is None:
                        continue
                    aug[row], aug[piv] = aug[piv], aug[row]
                    inv_pv = fdiv(Q(1), aug[row][col])
                    aug[row] = [v * inv_pv for v in aug[row]]
                    for r in range(k):
                        if r != row and aug[r][col] != 0:
                            fac = aug[r][col]
                            aug[r] = [aug[r][j] - fac * aug[row][j] for j in range(k + 1)]
                    piv_cols.append(col)
                    row += 1
                inconsistent = any(aug[r][k] != 0 for r in range(len(piv_cols), k))
                if not inconsistent:
                    p_F = [Q(0)] * k
                    for r, col in enumerate(piv_cols):
                        p_F[col] = aug[r][k]
                else:
                    non_piv = [col for col in range(k) if col not in piv_cols]
                    p_F = None
                    for np_c in non_piv:
                        v = [Q(0)] * k
                        v[np_c] = Q(1)
                        for r, col in enumerate(piv_cols):
                            v[col] = -aug[r][np_c]
                        dg = sum((grad[F_list[a]] * v[a] for a in range(k)), Q(0))
                        if dg != 0:
                            p_F = [-x for x in v] if dg > 0 else v
                            break
                    assert p_F is not None
            is_null = all(
                sum((G_FF[a][b] * p_F[b] for b in range(k)), Q(0)) == 0 for a in range(k)
            )
            alpha: Fraction | None = None if is_null else Q(1)
            blocker = None
            for a, idx in enumerate(F_list):
                if p_F[a] < 0:
                    step = fdiv(-z[idx], p_F[a])
                    if alpha is None or step < alpha:
                        alpha = step
                        blocker = idx
            assert alpha is not None
            for a, idx in enumerate(F_list):
                z[idx] = z[idx] + alpha * p_F[a]
            if blocker is not None:
                z[blocker] = Q(0)
                free.remove(blocker)
                continue
        grad = [sum((G[i][j] * z[j] for j in range(n)), Q(0)) + c[i] for i in range(n)]
        neg_cands = [i for i in range(n) if i not in free and grad[i] < 0]
        if not neg_cands:
            assert all(z[i] >= 0 for i in range(n))
            assert all(grad[i] >= 0 for i in range(n))
            assert sum((z[i] * grad[i] for i in range(n)), Q(0)) == 0
            opt = fdiv(
                sum((z[i] * G[i][j] * z[j] for i in range(n) for j in range(n)), Q(0)),
                Q(2),
            ) + sum((c[i] * z[i] for i in range(n)), Q(0))
            return opt, z, grad
        enter = min(neg_cands, key=lambda i: (grad[i], i))
        free.add(enter)
    raise RuntimeError("solve_nonneg_qp_exact did not converge")


def simplex_packing_exact(
    c: list[Fraction], A_rows: list[list[Fraction]], b_rhs: list[Fraction]
):
    """Exact rational simplex for:
      Dual (packing):  maximize sum_j b_rhs[j] * y_j  s.t.  sum_j A_rows[j][i] y_j <= c[i], y >= 0
      Primal (cover):  minimize sum_i c[i] * z_i      s.t.  sum_i A_rows[j][i] z_i >= b_rhs[j], z >= 0.
    """
    m = len(A_rows)
    n = len(c)
    T = []
    for i in range(n):
        row = [A_rows[j][i] for j in range(m)] + [Q(1) if k == i else Q(0) for k in range(n)] + [c[i]]
        T.append(row)
    T.append([-b_rhs[j] for j in range(m)] + [Q(0)] * n + [Q(0)])
    basis = [m + i for i in range(n)]
    ncols = m + n
    while True:
        enter = next((col for col in range(ncols) if T[n][col] < 0), -1)
        if enter == -1:
            break
        leave = -1
        best_r: Fraction | None = None
        for i in range(n):
            if T[i][enter] > 0:
                r = fdiv(T[i][ncols], T[i][enter])
                if best_r is None or r < best_r or (r == best_r and basis[i] < basis[leave]):
                    best_r = r
                    leave = i
        assert leave != -1
        inv_p = fdiv(Q(1), T[leave][enter])
        T[leave] = [v * inv_p for v in T[leave]]
        for i in range(n + 1):
            if i != leave and T[i][enter] != 0:
                fac = T[i][enter]
                T[i] = [T[i][col] - fac * T[leave][col] for col in range(ncols + 1)]
        basis[leave] = enter
    y = [Q(0)] * m
    for i in range(n):
        if basis[i] < m:
            y[basis[i]] = T[i][ncols]
    z = [T[n][m + i] for i in range(n)]
    opt = T[n][ncols]
    assert sum((y[j] * b_rhs[j] for j in range(m)), Q(0)) == opt
    assert sum((z[i] * c[i] for i in range(n)), Q(0)) == opt
    assert all(v >= 0 for v in y) and all(v >= 0 for v in z)
    for i in range(n):
        assert sum((A_rows[j][i] * y[j] for j in range(m)), Q(0)) <= c[i]
    for j in range(m):
        assert sum((A_rows[j][i] * z[i] for i in range(n)), Q(0)) >= b_rhs[j]
    return opt, z, y


# ============================================================================
# Core Engine 3: Exact Zero-Float LLL & Multi-Scale Frank-Tardos Compression
#                (Lemmas 4.1, 5.1, 5.3-5.4) + Market-Clearing (§6.1-6.6)
# ============================================================================

def lll_reduce_exact(basis: list[list[Fraction]], delta: Fraction = Q(3, 4)) -> list[list[Fraction]]:
    """Exact zero-float Lenstra-Lenstra-Lovasz (LLL) lattice basis reduction over Q."""
    m = len(basis)
    B = [list(v) for v in basis]

    def gs(vecs: list[list[Fraction]]):
        k = len(vecs)
        d = len(vecs[0])
        Bstar = []
        mu = [[Q(0)] * k for _ in range(k)]
        Bnorm = [Q(0)] * k
        for i in range(k):
            v = list(vecs[i])
            for j in range(i):
                mu[i][j] = fdiv(dot_q(vecs[i], Bstar[j]), Bnorm[j])
                v = [v[t] - mu[i][j] * Bstar[j][t] for t in range(d)]
            Bstar.append(v)
            Bnorm[i] = dot_q(v, v)
        return Bstar, mu, Bnorm

    Bstar, mu, Bnorm = gs(B)
    k = 1
    while k < m:
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > Q(1, 2):
                r = round_nearest_int(mu[k][j])
                B[k] = [B[k][t] - Q(r) * B[j][t] for t in range(len(B[k]))]
                Bstar, mu, Bnorm = gs(B)
        if Bnorm[k] >= (delta - mu[k][k - 1] * mu[k][k - 1]) * Bnorm[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            Bstar, mu, Bnorm = gs(B)
            k = max(k - 1, 1)
    return B


def frank_tardos_exact(w: list[Fraction], M_bound: int) -> tuple[list[int], int, int]:
    """Exact Lemma 5.3-5.4 multi-scale Frank-Tardos rounding over Q.
    Preserves the EXACT sign (>, <, AND == 0) of a^T w for EVERY integer a with ||a||_1 <= M_bound.
    """
    m = len(w)
    eps = fdiv(Q(1), Q(2 * M_bound))
    C_int = (1 << ((m * (m + 1) + 1) // 2)) * ((4 * M_bound) ** (m + 1))
    C = Q(C_int)
    w_rem = list(w)
    z_list = []
    while any(v != 0 for v in w_rem):
        X = max(abs(v) for v in w_rem)
        u = [fdiv(v, X) for v in w_rem]
        lat = [[Q(1) if j == i else Q(0) for j in range(m)] + [Q(0)] for i in range(m)]
        lat.append([-u[j] for j in range(m)] + [fdiv(Q(1), C)])
        red = lll_reduce_exact(lat)
        vec = red[0]
        q_frac = vec[m] * C
        assert q_frac.denominator == 1 and q_frac.numerator != 0
        q = q_frac.numerator
        if q < 0:
            vec = [-v for v in vec]
            q = -q
        assert 1 <= q <= C_int
        z = []
        for j in range(m):
            zj = vec[j] + Q(q) * u[j]
            assert zj.denominator == 1
            z.append(zj.numerator)
            assert abs(zj.numerator) <= q
            assert abs(Q(q) * u[j] - Q(zj.numerator)) <= eps
        lam = fdiv(X, Q(q))
        z_list.append(z)
        w_rem = [w_rem[j] - lam * Q(z[j]) for j in range(m)]
        assert max(abs(v) for v in w_rem) <= eps * lam
        assert len(z_list) <= m
    p = len(z_list)
    base = 2 * C_int * M_bound + 1
    w_tilde = [0] * m
    for idx, z in enumerate(z_list):
        mult = base ** (p - 1 - idx)
        for j in range(m):
            w_tilde[j] += mult * z[j]
    return w_tilde, p, C_int


def lll_compress_certificate(w: list[Fraction], check_fn, max_exp: int = 60):
    """Adaptive LLL simultaneous Diophantine rounding on the Lemma 5.3 lattice."""
    m = len(w)
    X = max(abs(v) for v in w)
    assert X > 0
    u = [fdiv(v, X) for v in w]
    for exp in range(1, max_exp + 1):
        C = Q(1 << exp)
        lat = [[Q(1) if j == i else Q(0) for j in range(m)] + [Q(0)] for i in range(m)]
        lat.append([-u[j] for j in range(m)] + [fdiv(Q(1), C)])
        red = lll_reduce_exact(lat)
        for vec in red:
            q_frac = vec[m] * C
            assert q_frac.denominator == 1
            q = q_frac.numerator
            if q == 0:
                continue
            if q < 0:
                vec = [-v for v in vec]
                q = -q
            z = []
            for j in range(m):
                zj = vec[j] + Q(q) * u[j]
                assert zj.denominator == 1
                z.append(zj.numerator)
            if check_fn(z):
                return z, exp
    return None, None


def solve_market_clearing_exact(
    N: int, experts: list[list[tuple[Fraction, int, int]]], weights: list[Fraction]
):
    """Exact rational minimizer of Phi(y) = sum_e w_e max(0, max_{(b,i,h)} (b - h*y_i)) (§6.1)."""
    E = len(experts)
    opts = []
    for e, opt_list in enumerate(experts):
        for b, i, h in opt_list:
            opts.append((e, b, i, h))
    M = len(opts)
    R = E + 2 * N
    T = []
    for e in range(E):
        row = [Q(1) if opts[m][0] == e else Q(0) for m in range(M)]
        row += [Q(1) if r == e else Q(0) for r in range(R)]
        row += [weights[e]]
        T.append(row)
    for i in range(N):
        row = [Q(opts[m][3]) if opts[m][2] == i else Q(0) for m in range(M)]
        row += [Q(1) if r == E + i else Q(0) for r in range(R)]
        row += [Q(0)]
        T.append(row)
    for i in range(N):
        row = [Q(-opts[m][3]) if opts[m][2] == i else Q(0) for m in range(M)]
        row += [Q(1) if r == E + N + i else Q(0) for r in range(R)]
        row += [Q(0)]
        T.append(row)
    T.append([-opts[m][1] for m in range(M)] + [Q(0)] * R + [Q(0)])
    basis = [M + r for r in range(R)]
    ncols = M + R
    stagnant = 0
    prev_obj = T[R][ncols]
    while True:
        use_bland = stagnant >= 20
        enter = -1
        best_rc = Q(0)
        for col in range(ncols):
            rc = T[R][col]
            if rc < 0:
                if use_bland:
                    enter = col
                    break
                if rc < best_rc:
                    best_rc = rc
                    enter = col
        if enter == -1:
            break
        leave = -1
        best_r: Fraction | None = None
        for r in range(R):
            if T[r][enter] > 0:
                rat = fdiv(T[r][ncols], T[r][enter])
                if best_r is None or rat < best_r or (rat == best_r and basis[r] < basis[leave]):
                    best_r = rat
                    leave = r
        assert leave != -1
        inv_p = fdiv(Q(1), T[leave][enter])
        T[leave] = [v * inv_p for v in T[leave]]
        for r in range(R + 1):
            if r != leave and T[r][enter] != 0:
                fac = T[r][enter]
                T[r] = [T[r][c] - fac * T[leave][c] for c in range(ncols + 1)]
        basis[leave] = enter
        if T[R][ncols] == prev_obj:
            stagnant += 1
        else:
            stagnant = 0
            prev_obj = T[R][ncols]
    y = [T[R][M + E + i] - T[R][M + E + N + i] for i in range(N)]
    phi_opt = T[R][ncols]
    phi_eval = sum(
        (weights[e] * max([Q(0)] + [b - Q(h) * y[i] for b, i, h in experts[e]]) for e in range(E)),
        Q(0),
    )
    assert phi_eval == phi_opt
    return y, phi_opt


# ============================================================================
# Digraph Builders & Exact Structural Predicates (BT(k=4) & CH(3) Benchmarks)
# ============================================================================

def is_oriented_sets(n: int, adj: list[set[int]]) -> bool:
    return all(u not in adj[u] and all(u not in adj[v] for v in adj[u]) for u in range(n))


def is_tri_free_sets(n: int, adj: list[set[int]]) -> bool:
    for u in range(n):
        for v in adj[u]:
            for w in adj[v]:
                if u in adj[w]:
                    return False
    return True


def is_arc_dom_sets(n: int, adj: list[set[int]]) -> bool:
    inn = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            inn[v].add(u)
    return all(bool(inn[u] & inn[v]) for u in range(n) for v in adj[u])


def girth_and_shortest_cycles(n: int, adj: list[set[int]]):
    g = n + 1
    for s in range(n):
        dist = [-1] * n
        q: deque[int] = deque()
        for w in adj[s]:
            dist[w] = 1
            q.append(w)
        while q:
            u = q.popleft()
            if dist[u] >= g:
                break
            for w in adj[u]:
                if w == s:
                    if dist[u] + 1 < g:
                        g = dist[u] + 1
                elif dist[w] == -1:
                    dist[w] = dist[u] + 1
                    q.append(w)
    if g > n:
        return None, []
    cycs = []

    def dfs(start: int, path: list[int], vis: set[int]):
        u = path[-1]
        if len(path) == g:
            if start in adj[u]:
                cycs.append(tuple(path))
            return
        for w in sorted(adj[u]):
            if w > start and w not in vis:
                vis.add(w)
                path.append(w)
                dfs(start, path, vis)
                path.pop()
                vis.remove(w)

    for s in range(n):
        dfs(s, [s], {s})
    return g, cycs


def min_weight_cycle(n: int, adj: list[set[int]], z: list[Fraction]):
    """Exact Dijkstra shortest-cycle separation oracle for vertex weights z >= 0."""
    best_w: Fraction | None = None
    best_cyc: tuple[int, ...] | None = None
    for s in range(n):
        dist: list[Fraction | None] = [None] * n
        parent = [-1] * n
        used = [False] * n
        for v in adj[s]:
            dist[v] = z[s]
            parent[v] = s
        while True:
            u = -1
            du: Fraction | None = None
            for i in range(n):
                di = dist[i]
                if not used[i] and di is not None:
                    if du is None or di < du:
                        du = di
                        u = i
            if u == -1 or du is None:
                break
            if best_w is not None and du >= best_w:
                break
            used[u] = True
            if u == s:
                cyc = []
                cur = parent[s]
                while cur != s:
                    cyc.append(cur)
                    cur = parent[cur]
                cyc.append(s)
                cyc.reverse()
                best_w = du
                best_cyc = tuple(cyc)
                break
            for v in adj[u]:
                cand = du + z[u]
                dv = dist[v]
                if dv is None or cand < dv:
                    dist[v] = cand
                    parent[v] = u
    assert best_cyc is not None and best_w is not None
    assert sum((z[v] for v in best_cyc), Q(0)) == best_w
    return best_w, best_cyc


def build_H30():
    n = 30
    adj = [set() for _ in range(n)]
    for u in range(25):
        for s in (1, 2, 8, 10, 11, 19):
            adj[u].add((u + s) % 25)
    for k in range(5):
        w = 25 + k
        for r in (0, 1, 3, 14):
            adj[(r + 5 * k) % 25].add(w)
        for r in (5, 8, 10, 11):
            adj[w].add((r + 5 * k) % 25)
    return n, adj


def build_mixed12():
    n = 12
    adj = [set() for _ in range(n)]
    drop2 = {0, 1, 2, 6, 7}
    for u in range(n):
        for s in (2, 3, 4, 5, 11):
            if s == 2 and u in drop2:
                continue
            adj[u].add((u + s) % n)
    return n, adj


def build_sharp10():
    masks = [110, 156, 432, 596, 225, 450, 900, 777, 523, 23]
    return 10, [{v for v in range(10) if masks[u] & (1 << v)} for u in range(10)]


def build_C15_1248():
    return 15, [{(u + s) % 15 for s in (1, 2, 4, 8)} for u in range(15)]


def build_C11_12():
    return 11, [{(u + s) % 11 for s in (1, 2)} for u in range(11)]


def build_C19():
    return 19, [{(u + s) % 19 for s in (1, 2, 6, 8, 14)} for u in range(19)]


def build_H30_cycL():
    """Triangle-free, arc-dominated, delta+>=4, |L|=6, H[L]=C_6 CYCLIC, H_od[L] EMPTY."""
    n = 30
    adj = [set() for _ in range(n)]
    for k in range(6):
        base = 4 * k
        for r in range(4):
            adj[base + r].add(base + ((r + 1) % 4))
        nxt = 4 * ((k + 1) % 6)
        for r in range(4):
            for s in range(4):
                adj[base + r].add(nxt + s)
    for k in range(6):
        wk = 24 + k
        w_nxt = 24 + ((k + 1) % 6)
        adj[wk].add(w_nxt)
        for r in range(4):
            adj[4 * k + r].add(wk)
            adj[4 * k + r].add(w_nxt)
        nxt = 4 * ((k + 1) % 6)
        for r in range(3):
            adj[wk].add(nxt + r)
    return n, adj


def build_H40_odCyc():
    """Triangle-free, arc-dominated, delta+>=4, |L|=8, BOTH H[L]=C_8 AND H_od[L]=C_8 CYCLIC,
    yet T_2(H) is feasible (L in S_max) with 520/520 Engine #71 clean 4-cycles!
    """
    m = 8
    n = 40
    adj = [set() for _ in range(n)]
    for k in range(m):
        base = 4 * k
        for r in range(4):
            adj[base + r].add(base + ((r + 1) % 4))
        for shift in (1, 2):
            nxt = 4 * ((k + shift) % m)
            for r in range(4):
                for s in range(4):
                    adj[base + r].add(nxt + s)
    for k in range(m):
        wk = 32 + k
        w_nxt = 32 + ((k + 1) % m)
        adj[wk].add(w_nxt)
        for r in range(4):
            adj[4 * k + r].add(wk)
            adj[4 * k + r].add(w_nxt)
        b1 = 4 * ((k + 1) % m)
        b2 = 4 * ((k + 2) % m)
        adj[wk].add(b1 + 0)
        adj[wk].add(b2 + 0)
        adj[wk].add(b2 + 1)
    return n, adj


def circulant_mat(n: int, shifts: list[int]) -> list[list[int]]:
    A = [[0] * n for _ in range(n)]
    for i in range(n):
        for s in shifts:
            A[i][(i + s) % n] = 1
    return A


def from_rows_mat(rows: list[list[int]]) -> list[list[int]]:
    n = len(rows)
    A = [[0] * n for _ in range(n)]
    for i, nbrs in enumerate(rows):
        for j in nbrs:
            A[i][j] = 1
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
                    A[u][bj * m + ((x + s) % m)] = 1
    return A


def eval_ch3_exact(A: list[list[int]]) -> dict:
    n = len(A)
    M = [[Q(1 if i == j else 3 * A[i][j]) for j in range(n)] for i in range(n)]
    x = solve_linear(M, [Q(1)] * n)
    assert x is not None and all(v > 0 for v in x)
    L = [[M[i][j] * x[j] for j in range(n)] for i in range(n)]
    st = [[L[j][i] - (Q(1) if i == j else Q(0)) for j in range(n)] for i in range(n)]
    st[-1] = [Q(1)] * n
    m = solve_linear(st, [Q(0)] * (n - 1) + [Q(1)])
    assert m is not None and all(v > 0 for v in m) and sum(m, Q(0)) == Q(1)
    for i in range(n):
        assert sum((L[j][i] * m[j] for j in range(n)), Q(0)) == m[i]
    h = [fdiv(m[i], x[i]) for i in range(n)]
    s = [sum((Q(A[i][j]) * x[j] for j in range(n)), Q(0)) for i in range(n)]
    t = [sum((Q(A[j][i]) * x[j] for j in range(n)), Q(0)) for i in range(n)]
    C = sum((m[i] * M[i][j] * m[j] for i in range(n) for j in range(n)), Q(0))
    assert C == sum((x[i] * h[i] * h[i] for i in range(n)), Q(0))
    return {"M": M, "x": x, "L": L, "m": m, "h": h, "s": s, "t": t, "C": C, "sigma": sum(x, Q(0))}


# ============================================================================
# SUITE 1: Two-Sided Tropical Linear Feasibility (Cor 12) & BT(k=4) 3-Tier
#          Tropical Swap Hierarchy
# ============================================================================

def suite_1() -> None:
    print("=== Suite 1: Two-Sided Tropical Linear Feasibility (Cor 12) & BT(k=4) 3-Tier Hierarchy ===")

    def run_bt_tropical(name: str, n: int, adj: list[set[int]], expect_tri_free: bool):
        assert is_oriented_sets(n, adj) and is_arc_dom_sets(n, adj)
        if expect_tri_free:
            assert is_tri_free_sets(n, adj)
        assert min(len(adj[v]) for v in range(n)) >= 4
        g, cycs = girth_and_shortest_cycles(n, adj)
        assert g is not None and cycs
        L = sorted(v for v in range(n) if len(adj[v]) == 4)
        inn = [set() for _ in range(n)]
        for u in range(n):
            for v in adj[u]:
                inn[v].add(u)
        Lidx = {v: i for i, v in enumerate(L)}
        HL_edges = [(Lidx[w], Lidx[u], Q(1)) for w in L for u in L if u in adj[w]]
        Hod_edges = [
            (Lidx[w], Lidx[u], Q(1)) for w in L for u in L if u in adj[w] and (adj[w] & adj[u])
        ]
        mu_HL, _ = karp_max_cycle_mean_and_potential(len(L), HL_edges)
        mu_Hod, _ = karp_max_cycle_mean_and_potential(len(L), Hod_edges)

        # Build exact two-sided tropical swap system T_2(H)
        rows_T2 = []
        seen = set()
        n_t2 = 0
        n_t1 = 0
        for C in cycs:
            Cset = set(C)
            for w in L:
                if w in Cset:
                    continue
                hits = [idx for idx, c in enumerate(C) if c in adj[w]]
                in_hits = [idx for idx, c in enumerate(C) if c in inn[w]]
                if len(hits) == 2 and in_hits:
                    for i in in_hits:
                        c1 = C[(i + 1) % g]
                        c2 = C[(i + 2) % g]
                        if c1 in adj[w] and c2 in adj[w]:
                            key = ("T2", c1, w)
                            if key not in seen:
                                seen.add(key)
                                rows_T2.append(([(c1, Q(1))], [(w, Q(0))]))
                                n_t2 += 1
                elif len(hits) == 3:
                    for i in range(g):
                        c0, c1, c2, c3 = C[i], C[(i + 1) % g], C[(i + 2) % g], C[(i + 3) % g]
                        if c1 in adj[w] and c2 in adj[w] and c3 in adj[w]:
                            ps = sorted(p for p in (inn[w] & adj[c0]) if p not in Cset and p != w)
                            for p in ps:
                                lhs = tuple(sorted({c1, c2}))
                                rhs = tuple(sorted({w, p}))
                                key = ("T1", lhs, rhs)
                                if key not in seen:
                                    seen.add(key)
                                    rows_T2.append(([(u, Q(1)) for u in lhs], [(v, Q(0)) for v in rhs]))
                                    n_t1 += 1

        S_max, x_sol, _, dual_cert, _ = solve_tropical_linear_feasibility(n, rows_T2)
        L_in_S = [w for w in L if w in S_max]
        L_in_U = [w for w in L if w not in S_max]

        clean_cnt = 0
        best_cnt = 0
        direct_pack_cnt = 0
        if L and not L_in_U:
            min_x = min(x_sol[v] for v in S_max if x_sol[v] is not None)
            W = [3 ** int(x_sol[v] - min_x) if x_sol[v] is not None else 0 for v in range(n)]
            best_phi = max(sum(W[v] for v in C) for C in cycs)
            best_cycs = [C for C in cycs if sum(W[v] for v in C) == best_phi]
            best_cnt = len(best_cycs)
            for C in best_cycs:
                Cset = set(C)
                bad_w = None
                for w in L:
                    if w in Cset:
                        continue
                    h = len(adj[w] & Cset)
                    if h >= 3 or (h == 2 and (inn[w] & Cset)):
                        bad_w = w
                        break
                if bad_w is None:
                    clean_cnt += 1
                else:
                    # Direct 3-cycle packing witness (C, C_w subset I(w), K subset E(C_w))!
                    # Verify C is disjoint from a cycle C_w in I(bad_w) and a third cycle disjoint from both
                    Cw = next((K for K in cycs if set(K).issubset(inn[bad_w]) and set(K).isdisjoint(Cset)), None)
                    assert Cw is not None
                    K3 = next((K for K in cycs if set(K).isdisjoint(Cset | set(Cw))), None)
                    assert K3 is not None
                    direct_pack_cnt += 1

        print(
            f"  [{name:11s}] n={n:2d} g={g} |L|={len(L):2d} | H[L]:{'ACYC' if mu_HL is None else 'CYC '} "
            f"H_od[L]:{'ACYC' if mu_Hod is None else 'CYC '}({len(Hod_edges):2d}) | "
            f"T2_rows={len(rows_T2):3d} ({n_t2} T2, {n_t1} T1) | "
            f"L_in_S={len(L_in_S)}/{len(L)} | "
            f"{f'CLEAN={clean_cnt}/{best_cnt}, 3-pack={direct_pack_cnt}' if not L_in_U and L else f'DUAL U={len(L_in_U)}, eps={dual_cert[3] if dual_cert else 0}'}"
        )
        return mu_HL, mu_Hod, len(L_in_S), len(L_in_U), clean_cnt, best_cnt, direct_pack_cnt, dual_cert

    # 1. Flagship non-prunable benchmarks H_30 and mixed12
    _, _, l_s, l_u, cl, bc, _, _ = run_bt_tropical("H_30", *build_H30(), True)
    assert l_s == 5 and l_u == 0 and cl == bc == 65
    _, _, l_s, l_u, cl, bc, _, _ = run_bt_tropical("mixed12", *build_mixed12(), False)
    assert l_s == 5 and l_u == 0 and cl == bc == 4

    # 2. Strict Tier-2 witness H_30_cycL: H[L]=C_6 CYCLIC (|L|=6 > 5), H_od[L] EMPTY (ACYCLIC!)
    mu_HL, mu_Hod, l_s, l_u, cl, bc, dp, _ = run_bt_tropical("H_30_cycL", *build_H30_cycL(), True)
    assert mu_HL is not None and mu_Hod is None and l_s == 6 and l_u == 0 and dp == bc == 6

    # 3. Strict Tier-3 witness H_40_odCyc: BOTH H[L]=C_8 AND H_od[L]=C_8 CYCLIC, yet T_2(H) puts 8/8 in S_max!
    mu_HL, mu_Hod, l_s, l_u, cl, bc, _, _ = run_bt_tropical("H_40_odCyc", *build_H40_odCyc(), True)
    assert mu_HL is not None and mu_Hod is not None and l_s == 8 and l_u == 0 and cl == bc == 520

    # 4. Genuine non-empty two-sided T_1 rescue gadget:
    #    4-cycle w0 -> w1 -> w2 -> w3 -> w0 in H_od[L], where w0->w1,w2 is a T_1 swap with non-low p=4!
    rows_1side = [
        ([(1, Q(1))], [(0, Q(0))]),
        ([(2, Q(1))], [(1, Q(0))]),
        ([(3, Q(1))], [(2, Q(0))]),
        ([(0, Q(1))], [(3, Q(0))]),
    ]
    rows_2side = [
        ([(1, Q(1)), (2, Q(1))], [(0, Q(0)), (4, Q(0))]),  # T_1 with non-low p=4!
        ([(2, Q(1))], [(1, Q(0))]),
        ([(3, Q(1))], [(2, Q(0))]),
        ([(0, Q(1))], [(3, Q(0))]),
    ]
    S1, _, _, dc1, _ = solve_tropical_linear_feasibility(5, rows_1side)
    S2, x2, _, dc2, _ = solve_tropical_linear_feasibility(5, rows_2side)
    assert S1 == [4] and dc1 is not None and dc1[0] == [0, 1, 2, 3]
    assert S2 == [0, 1, 2, 3, 4] and dc2 is None
    # Verify Base-3 weights strictly improve EVERY swap!
    min_x2 = min(v for v in x2 if v is not None)
    W2 = [3 ** int(v - min_x2) for v in x2 if v is not None]
    assert W2[0] + W2[4] > W2[1] + W2[2] and W2[1] > W2[2] > W2[3] > W2[0]
    print(f"  [T1-Rescue  ] 1-sided S_max={S1} (dual U={dc1[0]}) vs 2-sided T_2 S_max={S2}, Base-3 weights W={W2}!")

    # 5. Exact dual Min-strategy obstructions on cyclic-H[L] walls sharp10 and C_15[1,2,4,8]
    _, _, l_s, l_u, _, _, _, dc_s10 = run_bt_tropical("sharp10", *build_sharp10(), False)
    assert l_s == 0 and l_u == 9 and dc_s10 is not None
    _, _, l_s, l_u, _, _, _, dc_c15 = run_bt_tropical("C15_1248", *build_C15_1248(), True)
    assert l_s == 0 and l_u == 15 and dc_c15 is not None


# ============================================================================
# SUITE 2: Separation-Oracle Fractional FVS / Cycle-Packing LP & Regularized
#          L2-FVS Monotone-LCP KKT on BT Benchmarks
# ============================================================================

def suite_2() -> None:
    print("\n=== Suite 2: Separation-Oracle FracFVS (nu*=tau*) & L2-FVS Monotone-LCP KKT ===")

    def run_frac_fvs(name: str, n: int, adj: list[set[int]], expected_opt: Fraction):
        _, c0 = min_weight_cycle(n, adj, [Q(1)] * n)
        cycles = [c0]
        iters = 0
        while True:
            iters += 1
            A_rows = [[Q(1) if i in c else Q(0) for i in range(n)] for c in cycles]
            opt, z, y = simplex_packing_exact([Q(1)] * n, A_rows, [Q(1)] * len(cycles))
            w_min, cyc = min_weight_cycle(n, adj, z)
            if w_min >= Q(1):
                assert opt == expected_opt
                active = [(cycles[j], y[j]) for j in range(len(cycles)) if y[j] > 0]
                max_dy = max(w.denominator for _, w in active)
                print(
                    f"  [FracFVS  {name:10s}] iters={iters:2d}, active={len(active):2d} | "
                    f"nu*=tau*={opt} ({dec_str(opt, 4)}) | max_den(y)={max_dy}"
                )
                return opt, z, active
            cycles.append(cyc)

    def run_l2_fvs_qp(name: str, n: int, adj: list[set[int]], expected_norm2: Fraction, expected_nu: Fraction):
        _, c0 = min_weight_cycle(n, adj, [Q(1)] * n)
        cycles = [c0]
        iters = 0
        while True:
            iters += 1
            m = len(cycles)
            csets = [set(c) for c in cycles]
            G_C = [[Q(len(csets[a] & csets[b])) for b in range(m)] for a in range(m)]
            opt_dual, mu, w_sl = solve_nonneg_qp_exact(G_C, [Q(-1)] * m)
            z = [sum((mu[a] for a in range(m) if v in csets[a]), Q(0)) for v in range(n)]
            for a in range(m):
                assert sum((z[v] for v in cycles[a]), Q(0)) - Q(1) == w_sl[a]
            w_min, cyc = min_weight_cycle(n, adj, z)
            if w_min >= Q(1):
                norm2 = sum((v * v for v in z), Q(0))
                assert norm2 == sum(mu, Q(0)) == -Q(2) * opt_dual == expected_norm2
                z_max = max(z)
                nu_lb = fdiv(sum(mu, Q(0)), z_max)
                tau_ub = sum(z, Q(0))
                assert nu_lb == tau_ub == expected_nu
                y_pack = [fdiv(mu[a], z_max) for a in range(m) if mu[a] > 0]
                max_dy = max(v.denominator for v in y_pack)
                print(
                    f"  [L2-KKT   {name:10s}] iters={iters:2d}, active={len(y_pack):2d} | "
                    f"||z*||_2^2={norm2} | nu_lb=tau_ub={nu_lb} | max_den(y)={max_dy}"
                )
                return norm2, max_dy
            cycles.append(cyc)

    run_frac_fvs("C11_12", *build_C11_12(), Q(11, 6))
    run_frac_fvs("sharp10", *build_sharp10(), Q(10, 3))
    run_frac_fvs("mixed12", *build_mixed12(), Q(4))
    _, _, act_c15 = run_frac_fvs("C15_1248", *build_C15_1248(), Q(15, 4))
    run_frac_fvs("C19", *build_C19(), Q(19, 4))
    run_frac_fvs("H_30", *build_H30(), Q(15, 2))

    run_l2_fvs_qp("C11_12", *build_C11_12(), Q(11, 36), Q(11, 6))
    run_l2_fvs_qp("sharp10", *build_sharp10(), Q(10, 9), Q(10, 3))
    run_l2_fvs_qp("mixed12", *build_mixed12(), Q(4, 3), Q(4))
    _, l2_den_c15 = run_l2_fvs_qp("C15_1248", *build_C15_1248(), Q(15, 16), Q(15, 4))
    simplex_den_c15 = max(w.denominator for _, w in act_c15)
    assert simplex_den_c15 == 560 and l2_den_c15 == 744
    print(
        f"  Verified exact zero duality gap (nu_lb = nu* = tau* = tau_ub) on ALL 4 L2-FVS-QP benchmarks "
        f"(C15_1248: simplex max_den(y)={simplex_den_c15}, L2-KKT max_den(y)={l2_den_c15}, uniform z*=1/4)."
    )


# ============================================================================
# SUITE 3: CH(3) Tropical Potentials, Cycle-Mean Laws, & Tropical Barriers
# ============================================================================

def suite_3() -> None:
    print("\n=== Suite 3: CH(3) Tropical Potentials, Cycle-Mean Laws, & Tropical Separation Barriers ===")
    c4_c4 = from_rows_mat([[1, 4], [2, 4], [3, 4], [0, 4], [5], [6], [0, 1, 2, 3]])
    g7_asym = from_rows_mat([[3, 5], [4, 6], [1, 3, 4], [1, 6], [0], [2], [4, 5]])
    g8_diff = from_rows_mat([[2, 4], [3, 6], [1, 5], [0, 6], [1, 2], [7], [0, 5], [0, 1, 3, 4]])
    d12_pos = k_orbit_zm(4, [[[1], [0], [0]], [[1, 2], [], [0, 1]], [[1, 2], [1], []]])

    bank = [
        ("C4", circulant_mat(4, [1])),
        ("I(7,2)", circulant_mat(7, [1, 2])),
        ("C4[C4,1^3]", c4_c4),
        ("G7_asym", g7_asym),
        ("G8_diff", g8_diff),
        ("D12_pos", d12_pos),
    ]
    for nm, A in bank:
        n = len(A)
        r = eval_ch3_exact(A)
        # 1. Exact load tropical potential: phi_v >= max_{u in O_v} (phi_u + x_v - 1/4)
        edges_x = [(v, u, r["x"][v] - Q(1, 4)) for v in range(n) for u in range(n) if A[v][u]]
        mu_x, phi_x = karp_max_cycle_mean_and_potential(n, edges_x)
        assert mu_x is not None and mu_x <= 0
        if nm == "C4":
            assert mu_x == 0
        else:
            assert mu_x < 0
        for v, u, w in edges_x:
            assert phi_x[v] >= phi_x[u] + w
        # 2. Exact dual-stationary tropical potential: psi_v >= max_{u in O_v} (psi_u + 4 m_v - h_v)
        edges_m = [(v, u, Q(4) * r["m"][v] - r["h"][v]) for v in range(n) for u in range(n) if A[v][u]]
        mu_m, psi_m = karp_max_cycle_mean_and_potential(n, edges_m)
        assert mu_m is not None and mu_m <= 0
        for v, u, w in edges_m:
            assert psi_m[v] >= psi_m[u] + w
        # 3. Ratio obstruction: max cycle mean of t_v / s_v - 1 >= 0
        edges_ts = [(v, u, fdiv(r["t"][v], r["s"][v]) - Q(1)) for v in range(n) for u in range(n) if A[v][u]]
        mu_ts, _ = karp_max_cycle_mean_and_potential(n, edges_ts)
        assert mu_ts is not None and mu_ts >= 0
        # 4. Barrier 1: Two-sided tropical neighborhood game max_{u in I_v U R_v} x_u <= max_{u in O_v}(x_u + c)
        #    Universal threshold c* = 0 (c=0 feasible on all n, c=-1/100 infeasible on all n!)
        rows_0 = [
            ([(u, Q(0)) for u in range(n) if u != v and A[v][u] == 0], [(u, Q(0)) for u in range(n) if A[v][u] == 1])
            for v in range(n)
        ]
        rows_neg = [
            ([(u, Q(0)) for u in range(n) if u != v and A[v][u] == 0], [(u, Q(-1, 100)) for u in range(n) if A[v][u] == 1])
            for v in range(n)
        ]
        S0, _, _, _, _ = solve_tropical_linear_feasibility(n, rows_0)
        Sn, _, _, dc_n, _ = solve_tropical_linear_feasibility(n, rows_neg)
        assert len(S0) == n and len(Sn) == 0 and dc_n is not None and dc_n[3] == Q(1, 100)
        print(
            f"  [{nm:10s}] mu(x-1/4)={dec_str(mu_x)}<=0, mu(4m-h)={dec_str(mu_m)}<=0, "
            f"mu(t/s-1)={dec_str(mu_ts)}>=0 | TropGame c*=0 VERIFIED"
        )

    # Verify same universal threshold c* = 0 on non-QFree(3) directed triangle C_3!
    C3 = circulant_mat(3, [1])
    rows_c3_0 = [([(u, Q(0)) for u in range(3) if u != v and C3[v][u] == 0], [(u, Q(0)) for u in range(3) if C3[v][u] == 1]) for v in range(3)]
    rows_c3_neg = [([(u, Q(0)) for u in range(3) if u != v and C3[v][u] == 0], [(u, Q(-1, 100)) for u in range(3) if C3[v][u] == 1]) for v in range(3)]
    S0_3, _, _, _, _ = solve_tropical_linear_feasibility(3, rows_c3_0)
    Sn_3, _, _, dc_3, _ = solve_tropical_linear_feasibility(3, rows_c3_neg)
    assert len(S0_3) == 3 and len(Sn_3) == 0 and dc_3 is not None

    # Barrier 2: Tropical spectral radius (max geometric cycle mean) fails to separate D12^+ from M_*(263)!
    # D12^+ 3-block quotient: cycle 0 -> 1 -> 2 -> 0 has product (3/4)*(3/2)*(3/2) = 27/16 = 1.6875 > 1
    # M_*(263): cycle 0 -> 1 -> 2 -> 0 has product (329/263)*(411/263)*(378/263) = 51112782 / 18191447 ~ 2.8097? Wait:
    # Let's check exact products!
    rho3_d12 = Q(3, 4) * Q(3, 2) * Q(3, 2)
    rho3_m263 = Q(263 + 66, 263) * Q(263 + 148, 263) * Q(263 + 115, 263)
    # Also check M_*(1000) (still passes ALL L1-L4 with B > 0, C > 1!):
    rho3_m1000 = Q(1066, 1000) * Q(1148, 1000) * Q(1115, 1000)
    assert rho3_d12 == Q(27, 16) > Q(1)
    assert rho3_m263 > Q(1) and Q(1) < rho3_m1000 < rho3_d12
    print(
        f"  [Barrier 2 ] rho_trop^3(D12^+)={rho3_d12} ({dec_str(rho3_d12,4)}) > "
        f"rho_trop^3(M_*(1000))={dec_str(rho3_m1000,4)} > 1 (tropical eigenvalue CANNOT separate QFree(3) from M_*(D)!)"
    )


# ============================================================================
# SUITE 4: Rotated-SOC Perspective Homogenization (§7.2, Cor 6-7) &
#          Canonical Minimum-Norm Conic Separation on CH(3)
# ============================================================================

def suite_4() -> None:
    print("\n=== Suite 4: Rotated-SOC Perspective Homogenization (§7.2) & Canonical Min-Norm Conic Separation ===")
    c4_c4 = from_rows_mat([[1, 4], [2, 4], [3, 4], [0, 4], [5], [6], [0, 1, 2, 3]])
    g7_asym = from_rows_mat([[3, 5], [4, 6], [1, 3, 4], [1, 6], [0], [2], [4, 5]])
    g8_diff = from_rows_mat([[2, 4], [3, 6], [1, 5], [0, 6], [1, 2], [7], [0, 5], [0, 1, 3, 4]])
    g8_low = from_rows_mat([[3, 4, 7], [2, 5], [6], [2, 4], [1, 2], [0, 3], [0, 5, 7], [1, 3, 4]])
    d12_pos = k_orbit_zm(4, [[[1], [0], [0]], [[1, 2], [], [0, 1]], [[1, 2], [1], []]])

    # 4a. Exact LDL^T + Rotated-SOC Perspective certification of U_2 >= 0:
    #     h^T L_arc h <= (sigma - 1) * C  via s = 1 / (sigma - 1 + eps) (zero square roots!)
    for nm, A in [("I(7,2)", circulant_mat(7, [1, 2])), ("G7_asym", g7_asym), ("D12_pos", d12_pos)]:
        r = eval_ch3_exact(A)
        n = len(A)
        L_arc = [[Q(0)] * n for _ in range(n)]
        for i in range(n):
            for j in range(n):
                if A[i][j]:
                    w = r["x"][i] * r["x"][j]
                    L_arc[i][i] += w
                    L_arc[j][j] += w
                    L_arc[i][j] -= w
                    L_arc[j][i] -= w
        ok, _, d_vec, _ = exact_ldlt_psd_cert(L_arc)
        assert ok
        arc_e = sum((r["h"][i] * L_arc[i][j] * r["h"][j] for i in range(n) for j in range(n)), Q(0))
        lam = r["sigma"] - Q(1)
        u2 = lam * r["C"] - arc_e
        assert u2 >= 0
        # Perspective check with height shift eps = 1 (§7.2 Eq. (7.3)):
        #   h^T L_arc h <= (lam + eps)(C + eps)  <=>  s = 1/(lam + eps), h_bar = s*h:
        #   h_bar^T L_arc h_bar <= s * (C + eps)  (wait: RHS is s^2*(lam+eps)*(C+eps) = s*(C+eps)!)
        eps = Q(1)
        s = fdiv(Q(1), lam + eps)
        hbar = [s * v for v in r["h"]]
        lhs_p = sum((hbar[i] * L_arc[i][j] * hbar[j] for i in range(n) for j in range(n)), Q(0))
        assert lhs_p <= s * (r["C"] + eps)
        if lam > 0:
            s0 = fdiv(Q(1), lam)
            h0 = [s0 * v for v in r["h"]]
            assert sum((h0[i] * L_arc[i][j] * h0[j] for i in range(n) for j in range(n)), Q(0)) <= s0 * r["C"]
        rk = sum(1 for v in d_vec if v > 0)
        print(f"  [U2-RSOC  {nm:10s}] LDL^T rank={rk:2d}/{n:2d}, C={dec_str(r['C'])}, U2={dec_str(u2)}>=0 CERTIFIED")

    # 4b. Exact Perspective-Linearized KKT Certificate of C <= 1 (Feasible) vs C > 1 (Infeasible Dual!)
    def check_rsoc_kkt(name: str, M_mat: list[list[Fraction]], expect_feasible: bool):
        k = len(M_mat)
        x = solve_linear(M_mat, [Q(1)] * k)
        assert x is not None and all(v > 0 for v in x)
        L = [[M_mat[i][j] * x[j] for j in range(k)] for i in range(k)]
        G = [[fdiv(Q(2), x[i]) if i == j else Q(0) for j in range(k)] for i in range(k)]
        ok_psd, _, _, _ = exact_ldlt_psd_cert(G)
        assert ok_psd
        A_eq = [[L[j][i] - (Q(1) if i == j else Q(0)) for j in range(k)] for i in range(k - 1)]
        A_eq.append([Q(1)] * k)
        b_eq = [Q(0)] * (k - 1) + [Q(1)]
        m_eq = len(A_eq)
        KKT = [
            [G[i][j] for j in range(k)] + [A_eq[r][i] for r in range(m_eq)] for i in range(k)
        ] + [[A_eq[r][j] for j in range(k)] + [Q(0)] * m_eq for r in range(m_eq)]
        sol = solve_linear(KKT, [Q(0)] * k + b_eq)
        assert sol is not None
        m_star = sol[:k]
        mu_star = sol[k:]
        # Independent 3-line kernel KKT identity check:
        #   For EVERY m with A_eq m = b_eq:  m^T D_x^{-1} m >= -(1/2) m*^T G m* - mu*^T b_eq!
        for i in range(k):
            stat_i = sum((G[i][j] * m_star[j] for j in range(k)), Q(0)) + sum((A_eq[r][i] * mu_star[r] for r in range(m_eq)), Q(0))
            assert stat_i == 0
        dual_lb = -fdiv(
            sum((m_star[i] * G[i][j] * m_star[j] for i in range(k) for j in range(k)), Q(0)),
            Q(2),
        ) - sum((mu_star[r] * b_eq[r] for r in range(m_eq)), Q(0))
        C_val = sum((fdiv(m_star[i] * m_star[i], x[i]) for i in range(k)), Q(0))
        assert dual_lb == C_val
        assert (C_val <= Q(1)) == expect_feasible
        tag = "FEASIBLE (C<=1)" if expect_feasible else "INFEASIBLE (C>1 KKT DUAL!)"
        print(f"  [RSOC-KKT {name:10s}] C={dec_str(C_val)}, exact dual_lb={dec_str(dual_lb)} -> {tag}")

    for nm, A in [("I(7,2)", circulant_mat(7, [1, 2])), ("G7_asym", g7_asym)]:
        n = len(A)
        M = [[Q(1 if i == j else 3 * A[i][j]) for j in range(n)] for i in range(n)]
        check_rsoc_kkt(nm, M, True)
    K_a = [[Q(12), Q(-66), Q(53)], [Q(135), Q(12), Q(-148)], [Q(-115), Q(98), Q(16)]]
    M_263 = [[Q(1) - fdiv(K_a[i][j], Q(263)) for j in range(3)] for i in range(3)]
    check_rsoc_kkt("M_*(263)", M_263, False)
    M_bridge = [[Q(1), Q(9, 8), Q(0)], [Q(15, 16), Q(1), Q(15, 8)], [Q(9, 8), Q(0), Q(0)]]
    check_rsoc_kkt("Bridge_3/8", M_bridge, False)

    # 4c. Canonical Minimum-Norm Conic Projection min_{b >= 0} (1/2)||N b - e_j||_2^2 (Corollary 6!)
    #     Works uniformly on BOTH singular tight extremizers AND invertible SBAs!
    def check_min_norm_proj(name: str, N_mat: list[list[Fraction]], expected_max_d2: Fraction):
        n = len(N_mat)
        G = [[sum((N_mat[k][i] * N_mat[k][j] for k in range(n)), Q(0)) for j in range(n)] for i in range(n)]
        best_d2 = Q(0)
        best_j = -1
        for j in range(n):
            c = [-N_mat[j][i] for i in range(n)]
            opt_half, b_star, mu_star = solve_nonneg_qp_exact(G, c)
            d2 = Q(2) * opt_half + Q(1)
            y_f = [sum((N_mat[i][k] * b_star[k] for k in range(n)), Q(0)) - (Q(1) if i == j else Q(0)) for i in range(n)]
            assert sum((v * v for v in y_f), Q(0)) == d2
            for i in range(n):
                assert sum((N_mat[k][i] * y_f[k] for k in range(n)), Q(0)) == mu_star[i] >= 0
            assert y_f[j] == -d2
            if d2 > best_d2:
                best_d2 = d2
                best_j = j
        assert best_d2 == expected_max_d2
        print(f"  [MinNorm  {name:10s}] max_j dist^2(e_j, N*R>=0) = {best_d2} ({dec_str(best_d2)}) at j={best_j}")

    proj_cases = [
        ("C4(sing)", circulant_mat(4, [1]), Q(1, 4)),
        ("I72(sing)", circulant_mat(7, [1, 2]), Q(1, 7)),
        ("C4[C4,1^3]", c4_c4, Q(4, 13)),
        ("G7_asym", g7_asym, Q(59, 107)),
        ("G8_diff", g8_diff, Q(3, 5)),
        ("G8_low", g8_low, Q(347, 706)),
    ]
    for nm, A, exp_d2 in proj_cases:
        n = len(A)
        N_m = [[Q(1 if i == j else 3 * A[i][j]) - Q(1) for j in range(n)] for i in range(n)]
        check_min_norm_proj(nm, N_m, exp_d2)
    N_263 = [[fdiv(-K_a[i][j], Q(263)) for j in range(3)] for i in range(3)]
    check_min_norm_proj("M_*(263)", N_263, Q(0))


# ============================================================================
# SUITE 5: Exact LLL / Frank-Tardos Compression (Lemmas 4.1, 5.1, 5.3-5.4) &
#          Market-Clearing Extremal-Price Boosting (Thm 2, §6.1-6.5)
# ============================================================================

def suite_5() -> None:
    print("\n=== Suite 5: LLL / Frank-Tardos Compression (Lem 4.1, 5.3-5.4) & Market-Clearing (§6) ===")

    # 5a. Exact Lemma 5.3-5.4 Multi-Scale Frank-Tardos Compression + Lemma 4.1 Projection
    w_huge = [
        Q(10 ** 60 + 3, 10 ** 60 + 7),
        Q(2 * (10 ** 60) + 11, 10 ** 60 + 7),
        Q(-3 * (10 ** 60) - 14, 10 ** 60 + 7),
        Q(1, 10 ** 60 + 7),
    ]
    assert w_huge[0] + w_huge[1] + w_huge[2] == 0
    M_ft = 5
    w_ft, n_scales, _ = frank_tardos_exact(w_huge, M_ft)
    checked = 0
    for a0 in range(-M_ft, M_ft + 1):
        rem1 = M_ft - abs(a0)
        for a1 in range(-rem1, rem1 + 1):
            rem2 = rem1 - abs(a1)
            for a2 in range(-rem2, rem2 + 1):
                rem3 = rem2 - abs(a2)
                for a3 in range(-rem3, rem3 + 1):
                    vo = Q(a0) * w_huge[0] + Q(a1) * w_huge[1] + Q(a2) * w_huge[2] + Q(a3) * w_huge[3]
                    vn = a0 * w_ft[0] + a1 * w_ft[1] + a2 * w_ft[2] + a3 * w_ft[3]
                    so = 1 if vo > 0 else (-1 if vo < 0 else 0)
                    sn = 1 if vn > 0 else (-1 if vn < 0 else 0)
                    assert so == sn
                    checked += 1
    assert w_ft[0] + w_ft[1] + w_ft[2] == 0
    # Lemma 4.1 Projection transfer check on 1-variable strict/weak/boundary systems:
    assert (w_huge[0] + w_huge[1] + w_huge[2] < w_huge[3]) == (w_ft[0] + w_ft[1] + w_ft[2] < w_ft[3]) == True
    assert (w_huge[0] + w_huge[1] + w_huge[2] < 0) == (w_ft[0] + w_ft[1] + w_ft[2] < 0) == False
    assert (w_huge[0] + w_huge[1] + w_huge[2] <= 0) == (w_ft[0] + w_ft[1] + w_ft[2] <= 0) == True
    orig_b = max(v.numerator.bit_length() + v.denominator.bit_length() for v in w_huge)
    ft_b = max(abs(v).bit_length() for v in w_ft)
    print(f"  [Lem 5.4 FT] {orig_b}-bit -> {ft_b}-bit ({n_scales} scales), EXACT sign match on ALL {checked} forms ||a||_1<={M_ft} + Lem 4.1 projection!")

    # 5b. Adaptive LLL Compression on live CH(3) Farkas duals (MinNorm + B-row + 82-bit perturbed dual!)
    g7_asym = from_rows_mat([[3, 5], [4, 6], [1, 3, 4], [1, 6], [0], [2], [4, 5]])
    g8_diff = from_rows_mat([[2, 4], [3, 6], [1, 5], [0, 6], [1, 2], [7], [0, 5], [0, 1, 3, 4]])
    g8_low = from_rows_mat([[3, 4, 7], [2, 5], [6], [2, 4], [1, 2], [0, 3], [0, 5, 7], [1, 3, 4]])

    for nm, A in [("G7_asym", g7_asym), ("G8_diff", g8_diff), ("G8_low", g8_low)]:
        n = len(A)
        N_m = [[Q(1 if i == j else 3 * A[i][j]) - Q(1) for j in range(n)] for i in range(n)]
        B = invert_matrix(N_m)
        assert B is not None
        p_neg, q_neg = next((p, q) for p in range(n) for q in range(n) if B[p][q] < 0)
        y_row = [B[p_neg][k] for k in range(n)]
        y_prim = clear_to_primitive_int(y_row)
        orig_tot = sum(abs(v).bit_length() for v in y_prim)

        def chk(z_int: list[int], Nm=N_m, qn=q_neg, sz=n) -> bool:
            return z_int[qn] < 0 and all(
                sum(Nm[k][i].numerator * z_int[k] for k in range(sz)) >= 0 for i in range(sz)
            )

        z_c, e_c = lll_compress_certificate(y_row, chk)
        assert z_c is not None and chk(z_c)
        comp_tot = sum(abs(v).bit_length() for v in z_c)
        print(f"  [LLL B-row {nm:7s}] {orig_tot:3d} total bits -> {comp_tot:2d} total bits (C=2^{e_c}, z={z_c})")

    # Also test Neon 166's 82-bit G7_asym cross-reciprocity denominator scale embedded into a strict Farkas witness:
    # Take y_82 = y_minnorm(G7_asym) + (1 / 3798969052644959347820449) * e_2 (perturbation preserving N^T y >= 0, y_5 < 0)!
    n7 = 7
    N7 = [[Q(1 if i == j else 3 * g7_asym[i][j]) - Q(1) for j in range(n7)] for i in range(n7)]
    G7 = [[sum((N7[k][i] * N7[k][j] for k in range(n7)), Q(0)) for j in range(n7)] for i in range(n7)]
    _, b5, _ = solve_nonneg_qp_exact(G7, [-N7[5][i] for i in range(n7)])
    y_mn7 = [sum((N7[i][k] * b5[k] for k in range(n7)), Q(0)) - (Q(1) if i == 5 else Q(0)) for i in range(n7)]
    huge_den = 3798969052644959347820449  # exact 82-bit denominator of C_x on G7_asym from Neon 166!
    assert huge_den.bit_length() == 82
    # Add tiny multiple of a strictly interior Farkas witness y_mn7 scaled by 1 + 1/huge_den on coord 5 (Wait: keep N^T y >= 0!)
    # Notice B_row + (1/huge_den) * y_mn7 is an EXACT valid Farkas dual with > 82-bit entries!
    B7 = invert_matrix(N7)
    assert B7 is not None
    p7, q7 = next((p, q) for p in range(n7) for q in range(n7) if B7[p][q] < 0 and q == 5)
    y_82 = [B7[p7][k] + fdiv(y_mn7[k], Q(huge_den)) for k in range(n7)]
    assert y_82[5] < 0 and all(sum((N7[k][i] * y_82[k] for k in range(n7)), Q(0)) >= 0 for i in range(n7))
    y_82_prim = clear_to_primitive_int(y_82)
    bits_82_max = max(abs(v).bit_length() for v in y_82_prim)
    bits_82_tot = sum(abs(v).bit_length() for v in y_82_prim)
    assert bits_82_max >= 82
    z_82, e_82 = lll_compress_certificate(
        y_82, lambda z: z[5] < 0 and all(sum(N7[k][i].numerator * z[k] for k in range(n7)) >= 0 for i in range(n7))
    )
    assert z_82 is not None
    bits_z82_tot = sum(abs(v).bit_length() for v in z_82)
    print(
        f"  [LLL 82-bit G7_asym] max_bits={bits_82_max} ({bits_82_tot} tot bits) -> "
        f"max_bits={max(abs(v).bit_length() for v in z_82)} ({bits_z82_tot} tot bits, C=2^{e_82}, z={z_82})!"
    )

    # Also compress a genuine BT fractional cycle-packing LP dual on C15_1248 (max_den=560 -> tiny integers certifying nu* > 3!)
    n15, adj15 = build_C15_1248()
    _, c0_15 = min_weight_cycle(n15, adj15, [Q(1)] * n15)
    cycs15 = [c0_15]
    while True:
        A15 = [[Q(1) if i in c else Q(0) for i in range(n15)] for c in cycs15]
        opt15, z15, y15 = simplex_packing_exact([Q(1)] * n15, A15, [Q(1)] * len(cycs15))
        wm15, nc15 = min_weight_cycle(n15, adj15, z15)
        if wm15 >= Q(1):
            break
        cycs15.append(nc15)
    act_cycs15 = [cycs15[j] for j in range(len(cycs15)) if y15[j] > 0]
    act_y15 = [y15[j] for j in range(len(cycs15)) if y15[j] > 0]
    # Append denominator slot = 1 to homogeneous vector (y_act, 1) so sum_{C ni v} y_C <= D and sum y_C > 3*D!
    w_bt15 = act_y15 + [Q(1)]
    w_bt15_prim = clear_to_primitive_int(w_bt15)
    orig_bt_tot = sum(abs(v).bit_length() for v in w_bt15_prim)
    orig_bt_den = w_bt15_prim[-1]

    def chk_bt15(z_int: list[int]) -> bool:
        D_val = z_int[-1]
        if D_val <= 0:
            return False
        yc = z_int[:-1]
        if any(v < 0 for v in yc):
            return False
        if sum(yc) <= 3 * D_val:
            return False
        for v in range(n15):
            if sum(yc[j] for j in range(len(act_cycs15)) if v in act_cycs15[j]) > D_val:
                return False
        return True

    z_bt15, e_bt15 = lll_compress_certificate(w_bt15, chk_bt15)
    assert z_bt15 is not None and chk_bt15(z_bt15)
    comp_bt_tot = sum(abs(v).bit_length() for v in z_bt15)
    comp_bt_den = z_bt15[-1]
    print(
        f"  [LLL BT C15_1248  ] nu*>3 packing: den={orig_bt_den} ({orig_bt_tot} tot bits) -> "
        f"den={comp_bt_den} ({comp_bt_tot} tot bits, sum/den={Q(sum(z_bt15[:-1]), comp_bt_den)}>3, C=2^{e_bt15})!"
    )

    # 5c. Market-Clearing Extremal-Price Boosting (§6.1-6.6): exact constants + live 25-round run!
    gamma = Q(3, 16)
    delta = Q(1, 5)
    hit4 = Q(1) - (Q(1) - gamma) ** 4
    gain_lb = Q(1) - Q(2) * (Q(1) - gamma) ** 4
    eta = Q(1, 16)
    eps_mc = Q(1, 256)
    C_lem63 = Q(80) * (Q(5, 2) ** 4)
    r_probes = (1 << 19) + 1
    sigma_lem64 = fdiv(eps_mc, Q(4))
    assert hit4 == Q(36975, 65536) > Q(1, 2)
    assert gain_lb == Q(4207, 32768) > Q(1, 8)
    assert eta * gain_lb - eta * eta > eps_mc
    assert C_lem63 == Q(3125)
    assert -Q(2) * eta + fdiv(sigma_lem64 * Q(r_probes), C_lem63) >= eps_mc
    # Check Lemma 6.1 leaf depth D for N = 30: least odd D with (5/4)^D > 2*N = 60
    D_leaf = 1
    while Q(5, 4) ** D_leaf <= Q(60):
        D_leaf += 2
    assert D_leaf == 19 and Q(5, 4) ** 19 > Q(60) and Q(5, 4) ** 17 <= Q(60)
    # Check Lemma 5.1 dissociated minor counting inequality at d = 2: D = 3^6 = 729
    d_m = 2
    D_dis = (d_m + 1) ** 6
    # 2^(2^D) > (1 + 2^(D+1) * (d!)^D)^((d*D + 1)^(d^2)): log2 check: D > (7*d^2 + 8) * log2(d + 1)
    assert D_dis == 729 > (7 * d_m * d_m + 8) * 2

    experts_mc = []
    for s0, s1, s2 in product([-1, 1], repeat=3):
        for d0, d1 in product([1, 2], repeat=2):
            experts_mc.append([(Q(d0), 0, s0), (Q(d1), 1, s1), (Q(1), 2, s2)])
    weights_mc = [Q(1)] * len(experts_mc)
    true_hyp = [(Q(2), 0, 1), (Q(1), 1, -1), (Q(1), 2, 1)]

    def adv_extremal_oracle(y: list[Fraction]) -> list[int]:
        surp = [b - Q(h) * y[i] for b, i, h in true_hyp]
        ms = max(surp)
        z = [-1, 1, -1]  # strictly wrong on every non-extremal coordinate!
        if ms >= 0:
            for k, (_, i, h) in enumerate(true_hyp):
                if surp[k] == ms:
                    z[i] = h
        return z

    hist_y = []
    for rnd in range(25):
        y, _ = solve_market_clearing_exact(3, experts_mc, weights_mc)
        assert all((Q(2) * v).denominator == 1 for v in y)
        if rnd < 4:
            for v in product([-1, 1], repeat=3):
                tg = Q(0)
                for e, opt_list in enumerate(experts_mc):
                    vals = [(Q(0), 0)] + [(b - Q(h) * y[i], h * v[i]) for b, i, h in opt_list]
                    mx = max(val for val, _ in vals)
                    ge = min(pay for val, pay in vals if val == mx)
                    tg += weights_mc[e] * Q(ge)
                assert tg <= 0
        z = adv_extremal_oracle(y)
        old_w = sum(weights_mc, Q(0))
        for e, opt_list in enumerate(experts_mc):
            vals = [(Q(0), 0)] + [(b - Q(h) * y[i], h * z[i]) for b, i, h in opt_list]
            mx = max(val for val, _ in vals)
            ge = min(pay for val, pay in vals if val == mx)
            weights_mc[e] = weights_mc[e] * (Q(1) + Q(1, 2) * Q(ge))
        assert sum(weights_mc, Q(0)) <= old_w
        hist_y.append(y)
    y_med = [sorted(hy[i] for hy in hist_y)[len(hist_y) // 2] for i in range(3)]
    assert all(Q(h) * y_med[i] >= b for b, i, h in true_hyp)
    print(
        f"  [MarketClr ] Lem 6.1-6.4 EXACT (hit4={hit4}, C={C_lem63}, D(N=30)={D_leaf}); "
        f"25-rnd half-integral Eq.(6.1) verified, median y={[str(v) for v in y_med]} meets ALL hidden demands!"
    )


# ============================================================================
# SUITE 6: Global Beigel-Tarui Truncation (ETH §2.9, Lemma 5.1-5.2) &
#          Elementary 2-Adic Ax-Katz Divisibility
# ============================================================================

def suite_6() -> None:
    print("\n=== Suite 6: Global Beigel-Tarui Truncation (ETH Lem 5.1-5.2) & 2-Adic Ax-Katz ===")

    def poly_mul(p: list[int], q: list[int]) -> list[int]:
        res = [0] * (len(p) + len(q) - 1)
        for i, a in enumerate(p):
            for j, b in enumerate(q):
                res[i + j] += a * b
        return res

    def build_bt_ej(ell: int) -> list[tuple[int, int]]:
        a = [1]
        for _ in range(ell):
            a = poly_mul(a, [1, -1])
        b = [comb(ell + j - 1, j) for j in range(ell)]
        p = poly_mul(a, b)
        while len(p) > 1 and p[-1] == 0:
            p.pop()
        e_list = []
        cur = list(p)
        for _ in range(ell):
            if len(cur) <= 2:
                r = cur + [0] * (2 - len(cur))
                e_list.append((r[0], r[1]))
                cur = [0]
            else:
                q_poly = [0] * (len(cur) - 2)
                rem = list(cur)
                for deg in range(len(rem) - 1, 1, -1):
                    c = rem[deg]
                    q_poly[deg - 2] = c
                    rem[deg] -= c
                    rem[deg - 1] += c
                e_list.append((rem[0], rem[1]))
                cur = q_poly
        assert all(c == 0 for c in cur)
        return e_list

    for ell in range(1, 6):
        ej = build_bt_ej(ell)
        mod = 1 << ell
        for y in range(-12, 16):
            h = y * (y - 1)
            val = sum((a + b * y) * (h ** j) for j, (a, b) in enumerate(ej))
            assert (val - (1 if y % 2 == 0 else 0)) % mod == 0

    # Test 6a: n=10, m=2 quadratic parity equations (d1=d2=2, d*=2): (2*2+1)*ell <= 10 - 4 + 4 = 10 => ell = 2 => 4 | N(P)
    n1 = 10
    ell1 = (n1 - 4 + 4) // 5
    assert ell1 == 2
    ej2 = build_bt_ej(ell1)
    cnt1 = 0
    tsum1 = 0
    for mask in range(1 << n1):
        x = [(mask >> i) & 1 for i in range(n1)]
        L1 = x[0] * x[1] + x[2] * x[3] + x[4] * x[5] + x[6] * x[7] + x[8] * x[9]
        L2 = x[0] * x[2] + x[1] * x[4] + x[3] * x[6] + x[5] * x[8] + x[7] * x[9] + x[0]
        if (L1 % 2 == 0) and (L2 % 2 == 0):
            cnt1 += 1
        B1 = [(ej2[j][0] + ej2[j][1] * L1) * ((L1 * (L1 - 1)) ** j) for j in range(ell1)]
        B2 = [(ej2[j][0] + ej2[j][1] * L2) * ((L2 * (L2 - 1)) ** j) for j in range(ell1)]
        prod_V = [sum(B1[j] * B2[s - j] for j in range(s + 1)) for s in range(ell1)]
        tsum1 += sum(prod_V)
    assert (tsum1 - cnt1) % (1 << ell1) == 0 and cnt1 % (1 << ell1) == 0

    # Test 6b: n=13, m=1 quadratic parity equation (d*=2): 5*ell <= 13 - 2 + 4 = 15 => ell = 3 => 8 | N(P)
    n2 = 13
    ell2 = (n2 - 2 + 4) // 5
    assert ell2 == 3
    ej3 = build_bt_ej(ell2)
    cnt2 = 0
    tsum2 = 0
    for mask in range(1 << n2):
        x = [(mask >> i) & 1 for i in range(n2)]
        L1 = x[0] * x[1] + x[2] * x[3] + x[4] * x[5] + x[6] * x[7] + x[8] * x[9] + x[10] * x[11] + x[12]
        if L1 % 2 == 0:
            cnt2 += 1
        tsum2 += sum((ej3[j][0] + ej3[j][1] * L1) * ((L1 * (L1 - 1)) ** j) for j in range(ell2))
    assert (tsum2 - cnt2) % (1 << ell2) == 0 and cnt2 % (1 << ell2) == 0

    print(
        f"  [Lem 5.1-5.2] e_j(Y) exact for ell=1..5; 2-Adic Ax-Katz: "
        f"(n=10,m=2,d*=2 => 2^2=4 | {cnt1}), (n=13,m=1,d*=2 => 2^3=8 | {cnt2}) EXACT!"
    )


def main() -> int:
    suite_1()
    suite_2()
    suite_3()
    suite_4()
    suite_5()
    suite_6()
    print("\nALL 6 NEON 174 EXACT ZERO-FLOAT SUITES PASSED.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
