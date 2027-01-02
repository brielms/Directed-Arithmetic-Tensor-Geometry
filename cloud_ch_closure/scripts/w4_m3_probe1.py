#!/usr/bin/env python3
"""W4-M3 Probe 1: Instant Obstruction, Hall-Circ Bridge, and Regimes 1-4 on n <= 12.

Exploratory script (uses pure Python stdlib; exact Dinic max-flow for P_univ, Statement (M),
and Hall-Circ, plus a clean two-phase Simplex LP to probe the Weak / Doubly-Weak / Tight cones).
"""

from __future__ import annotations

import itertools
import json
import os
import random
import time
from collections import deque
from fractions import Fraction


# ---------------------------------------------------------------------------
# Exact Dinic Max-Flow (works with exact ints or Fractions)
# ---------------------------------------------------------------------------

class Dinic:
    def __init__(self, n: int):
        self.n = n
        self.adj: list[list[list]] = [[] for _ in range(n)]

    def add_edge(self, u: int, v: int, cap):
        # [v, cap, rev_idx]
        self.adj[u].append([v, cap, len(self.adj[v])])
        self.adj[v].append([u, 0, len(self.adj[u]) - 1])

    def max_flow(self, s: int, t: int):
        flow = 0
        n = self.n
        adj = self.adj
        while True:
            level = [-1] * n
            level[s] = 0
            q = deque([s])
            while q:
                u = q.popleft()
                for v, cap, _ in adj[u]:
                    if cap > 0 and level[v] < 0:
                        level[v] = level[u] + 1
                        q.append(v)
            if level[t] < 0:
                break
            it = [0] * n

            def dfs(u: int, pushed):
                if u == t:
                    return pushed
                while it[u] < len(adj[u]):
                    e = adj[u][it[u]]
                    v, cap, rev = e
                    if cap > 0 and level[v] == level[u] + 1:
                        tr = dfs(v, pushed if pushed < cap else cap)
                        if tr > 0:
                            e[1] -= tr
                            adj[v][rev][1] += tr
                            return tr
                    it[u] += 1
                return 0

            while True:
                pushed = dfs(s, 10**30)
                if pushed == 0:
                    break
                flow += pushed
        # Return max_flow and reachable set S from s in residual graph
        vis = [False] * n
        vis[s] = True
        q = deque([s])
        while q:
            u = q.popleft()
            for v, cap, _ in adj[u]:
                if cap > 0 and not vis[v]:
                    vis[v] = True
                    q.append(v)
        return flow, vis


# ---------------------------------------------------------------------------
# Basic Digraph & Relation Helpers (adj is STRICT 0/1 with diagonal 0; refl = adj | I)
# ---------------------------------------------------------------------------

def refl_mat(adj: list[list[int]]) -> list[list[int]]:
    n = len(adj)
    return [[1 if (i == j or adj[i][j]) else 0 for j in range(n)] for i in range(n)]


def transpose_mat(adj: list[list[int]]) -> list[list[int]]:
    n = len(adj)
    return [[adj[j][i] for j in range(n)] for i in range(n)]


def bool_pow(A_refl: list[list[int]], q: int) -> list[list[int]]:
    n = len(A_refl)
    cur = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for _ in range(q):
        nxt = [[0] * n for _ in range(n)]
        for i in range(n):
            for k in range(n):
                if cur[i][k]:
                    row_k = A_refl[k]
                    row_i = nxt[i]
                    for j in range(n):
                        if row_k[j]:
                            row_i[j] = 1
        cur = nxt
    return cur


def directed_girth(adj: list[list[int]]) -> int:
    n = len(adj)
    best = n + 1
    for s in range(n):
        dist = [-1] * n
        q = deque()
        for v in range(n):
            if adj[s][v]:
                if v == s:
                    return 1
                dist[v] = 1
                q.append(v)
        while q:
            u = q.popleft()
            d = dist[u]
            if d + 1 >= best:
                continue
            for v in range(n):
                if adj[u][v]:
                    if v == s:
                        best = min(best, d + 1)
                    elif dist[v] == -1:
                        dist[v] = d + 1
                        q.append(v)
    return best


def is_strongly_connected(adj: list[list[int]]) -> bool:
    n = len(adj)
    for s in range(n):
        seen = {s}
        q = deque([s])
        while q:
            u = q.popleft()
            for v in range(n):
                if adj[u][v] and v not in seen:
                    seen.add(v)
                    q.append(v)
        if len(seen) < n:
            return False
    return True


def build_shells(adj: list[list[int]]):
    n = len(adj)
    N = [{j for j in range(n) if j != i and adj[i][j]} for i in range(n)]
    S = [set() for _ in range(n)]
    for i in range(n):
        for u in N[i]:
            for j in N[u]:
                if j != i and j not in N[i]:
                    S[i].add(j)
    T = [set() for _ in range(n)]
    for i in range(n):
        for j in S[i]:
            for k in N[j]:
                if k != i and k not in N[i] and k not in S[i]:
                    T[i].add(k)
    return N, S, T


# ---------------------------------------------------------------------------
# Exact Oracle 1: Hall-Circ(A, w)  <=>  forall Z, w(Z A^circ) >= w(Z)
# ---------------------------------------------------------------------------

def check_hall_circ(adj: list[list[int]], w: list[int | Fraction]):
    """Exact check via Dinic on bipartite graph (L = V, R = V, edges u->v iff adj[u][v]==1 & u!=v).
    Returns (ok: bool, deficit, bad_Z: list[int] or None)."""
    n = len(adj)
    W = sum(w)
    src = 2 * n
    snk = 2 * n + 1
    dinic = Dinic(2 * n + 2)
    INF = W * 2 + 1
    for u in range(n):
        dinic.add_edge(src, u, w[u])
        dinic.add_edge(n + u, snk, w[u])
        for v in range(n):
            if u != v and adj[u][v]:
                dinic.add_edge(u, n + v, INF)
    mf, vis = dinic.max_flow(src, snk)
    if mf == W:
        return True, 0, None
    # Z = {u in L : vis[u]} satisfies Z A^circ subset {v : vis[n+v]} and w(Z) - w(Z A^circ) = W - mf > 0
    bad_Z = [u for u in range(n) if vis[u]]
    ZA = set()
    for u in bad_Z:
        for v in range(n):
            if u != v and adj[u][v]:
                ZA.add(v)
    wZ = sum(w[u] for u in bad_Z)
    wZA = sum(w[v] for v in ZA)
    assert wZ - wZA == W - mf and wZ > wZA
    return False, wZ - wZA, bad_Z


# ---------------------------------------------------------------------------
# Exact Oracle 2: w/W in P_univ(A, w)  <=>  HallFlowCert(A, w, w)
# ---------------------------------------------------------------------------

def check_weak_sd_univ(adj: list[list[int]], w: list[int | Fraction]):
    """Exact check of p = w/W in P_univ(A, w) via exact max-flow on E_compat <-> nonArcs.
    Note: adj can have digons! A_refl = adj | I.
    Returns (ok: bool, max_val, bad_U: list[tuple[int,int]] or None).
    Here max_val = max_{z in [0,1]^{E_compat}} sum_i w_i * univCFZRow_i(A, w, z)."""
    n = len(adj)
    A = refl_mat(adj)
    E_compat = [(a, b) for a in range(n) for b in range(n) if a != b and A[b][a] == 0]
    non_arcs = [(i, k) for i in range(n) for k in range(n) if A[i][k] == 0]
    e_idx = {e: idx for idx, e in enumerate(E_compat)}
    na_idx = {ik: idx for idx, ik in enumerate(non_arcs)}

    mE = len(E_compat)
    mN = len(non_arcs)
    src = mE + mN
    snk = src + 1
    dinic = Dinic(snk + 1)

    tot_dem = sum(w[a] * w[b] for a, b in E_compat)
    INF = tot_dem * 2 + 1
    for idx, (a, b) in enumerate(E_compat):
        dinic.add_edge(src, idx, w[a] * w[b])
    for idx, (i, k) in enumerate(non_arcs):
        dinic.add_edge(mE + idx, snk, w[i] * w[k])

    # Edge e = (a, b) in E_compat -> (i, k) in non_arcs iff (A[i][a] and b == k) or (a == i and A[b][k])
    for idx, (a, b) in enumerate(E_compat):
        targets = set()
        for i in range(n):
            if A[i][a] and A[i][b] == 0:
                targets.add((i, b))
        for k in range(n):
            if A[b][k] and A[a][k] == 0:
                targets.add((a, k))
        for ik in targets:
            dinic.add_edge(idx, mE + na_idx[ik], INF)

    mf, vis = dinic.max_flow(src, snk)
    max_val = tot_dem - mf
    if max_val == 0:
        return True, 0, None
    # U = {e in E_compat : vis[e_idx]} gives binary witness z = 1_U with sum_i w_i univCFZRow_i = max_val > 0
    bad_U = [E_compat[idx] for idx in range(mE) if vis[idx]]
    return False, max_val, bad_U


def eval_univ_weighted_sum(adj: list[list[int]], w: list[int | Fraction], U: list[tuple[int, int]]):
    n = len(adj)
    A = refl_mat(adj)
    U_set = set(U)
    total = 0
    for i in range(n):
        pos = sum(w[j] for j in range(n) if j != i and A[j][i] == 0 and (i, j) in U_set)
        neg = 0
        for k in range(n):
            if A[i][k] == 0:
                # covered iff exists (a, k) in U with A[i][a] or (i, b) in U with A[b][k]
                cov = False
                for a in range(n):
                    if A[i][a] and (a, k) in U_set:
                        cov = True
                        break
                if not cov:
                    for b in range(n):
                        if A[b][k] and (i, b) in U_set:
                            cov = True
                            break
                if cov:
                    neg += w[k]
        total += w[i] * (pos - neg)
    return total


# ---------------------------------------------------------------------------
# Exact Oracle 3: w/W closes Statement (M) on C_3-free digraph A
# ---------------------------------------------------------------------------

def check_weak_sd_M(adj: list[list[int]], w: list[int | Fraction]):
    """Exact check of max_{z in [0,1]^S} sum_i w_i payoff_i(z) <= 0 via Dinic max-flow on S <-> T.
    Returns (ok: bool, max_val, bad_U: list[tuple[int,int]] or None)."""
    n = len(adj)
    N, S, T = build_shells(adj)
    S_edges = [(i, j) for i in range(n) for j in sorted(S[i])]
    T_pairs = [(i, k) for i in range(n) for k in sorted(T[i])]
    s_idx = {e: idx for idx, e in enumerate(S_edges)}
    t_idx = {p: idx for idx, p in enumerate(T_pairs)}

    mS = len(S_edges)
    mT = len(T_pairs)
    src = mS + mT
    snk = src + 1
    dinic = Dinic(snk + 1)

    sum_wN = sum(w[i] * w[j] for i in range(n) for j in N[i])
    sum_wS = sum(w[i] * w[j] for i, j in S_edges)
    sum_wT = sum(w[i] * w[k] for i, k in T_pairs)
    INF = (sum_wN + sum_wS + sum_wT) * 2 + 1

    for idx, (i, j) in enumerate(S_edges):
        dinic.add_edge(src, idx, w[i] * w[j])
    for idx, (i, k) in enumerate(T_pairs):
        dinic.add_edge(mS + idx, snk, w[i] * w[k])

    for tidx, (i, k) in enumerate(T_pairs):
        # Gamma(i, k): (i, j) for j in S[i] with adj[j][k]; (u, k) for u in N[i] with k in S[u]
        for j in S[i]:
            if adj[j][k]:
                dinic.add_edge(s_idx[(i, j)], mS + tidx, INF)
        for u in N[i]:
            if k in S[u]:
                dinic.add_edge(s_idx[(u, k)], mS + tidx, INF)

    mf, vis = dinic.max_flow(src, snk)
    max_val = sum_wN - mf
    if max_val <= 0:
        return True, max_val, None
    bad_U = [S_edges[idx] for idx in range(mS) if vis[idx]]
    return False, max_val, bad_U


def eval_M_weighted_sum(adj: list[list[int]], w: list[int | Fraction], U: list[tuple[int, int]]):
    n = len(adj)
    N, S, T = build_shells(adj)
    U_set = set(U)
    total = 0
    for i in range(n):
        val = sum(w[j] for j in N[i]) - sum(w[j] for j in S[i]) + sum(w[j] for j in S[i] if (i, j) in U_set)
        for k in T[i]:
            cov = any(adj[j][k] and (i, j) in U_set for j in S[i]) or any(k in S[u] and (u, k) in U_set for u in N[i])
            if cov:
                val -= w[k]
        total += w[i] * val
    return total


# ---------------------------------------------------------------------------
# Weakness / Doubly-Weakness Helpers
# ---------------------------------------------------------------------------

def Mq_rows(adj: list[list[int]], q: int) -> list[list[int]]:
    """Return matrix M_q where (M_q w)_i = q * w(N_1(i)) - w((A^q)^circ(i))."""
    n = len(adj)
    A = refl_mat(adj)
    Aq = bool_pow(A, q)
    M = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if j == i:
                continue
            c = 0
            if A[i][j]:
                c += q
            if Aq[i][j]:
                c -= 1
            M[i][j] = c
    return M


def check_weak_all_subsets(adj: list[list[int]], w: list[int | Fraction], q: int):
    """Exhaustive check of f_q(X) >= 0 for all X subset V (n <= 18)."""
    n = len(adj)
    A = refl_mat(adj)
    Aq = bool_pow(A, q)
    # Bitmasks for out-neighborhoods
    a_mask = [0] * n
    aq_mask = [0] * n
    for i in range(n):
        m1 = 0
        mq = 0
        for j in range(n):
            if A[i][j]:
                m1 |= (1 << j)
            if Aq[i][j]:
                mq |= (1 << j)
        a_mask[i] = m1
        aq_mask[i] = mq

    # Precompute subset weights
    w_sub = [0] * (1 << n)
    for mask in range(1, 1 << n):
        lsb = mask & -mask
        v = lsb.bit_length() - 1
        w_sub[mask] = w_sub[mask ^ lsb] + w[v]

    # Precompute XA and XAq via DP
    xa = [0] * (1 << n)
    xaq = [0] * (1 << n)
    min_val = None
    min_X = None
    for mask in range(1, (1 << n) - 1):
        lsb = mask & -mask
        v = lsb.bit_length() - 1
        prev = mask ^ lsb
        xa[mask] = xa[prev] | a_mask[v]
        xaq[mask] = xaq[prev] | aq_mask[v]
        val = q * w_sub[xa[mask] & ~mask] - w_sub[xaq[mask] & ~mask]
        if min_val is None or val < min_val:
            min_val = val
            min_X = mask
    if min_val is None:
        return True, 0, []
    bad = [i for i in range(n) if (min_X >> i) & 1]
    return (min_val >= 0), min_val, bad


# ---------------------------------------------------------------------------
# Clean Pure-Python Two-Phase Simplex LP Solver (float64 for fast exploration!)
# Maximizes c^T x subject to A_ub x <= b_ub, A_eq x = b_eq, x >= 0.
# ---------------------------------------------------------------------------

def solve_lp_max(c: list[float], A_ub: list[list[float]], b_ub: list[float],
                 A_eq: list[list[float]] | None = None, b_eq: list[float] | None = None,
                 eps: float = 1e-10, max_iter: int = 50000):
    """Standard two-phase simplex (maximize c^T x, x >= 0).
    Returns (status, opt_val, x) where status in {'optimal', 'infeasible', 'unbounded', 'iter_limit'}."""
    n = len(c)
    if A_eq is None:
        A_eq = []
        b_eq = []
    m_ub = len(A_ub)
    m_eq = len(A_eq)

    # Convert every row to Ax = b with b >= 0
    rows = []
    rhs = []
    n_slacks = m_ub
    art_cols = []

    # Variables: [0..n-1] original x, [n..n+m_ub-1] slacks (sign +1 for <=, -1 if negated)
    # Plus artificials for rows without a +1 unit slack column
    basic = []
    total_cols = n + m_ub

    for i in range(m_ub):
        row = [float(v) for v in A_ub[i]] + [0.0] * m_ub
        b = float(b_ub[i])
        if b >= -eps:
            row[n + i] = 1.0
            rows.append(row)
            rhs.append(max(0.0, b))
            basic.append(n + i)
        else:
            row = [-v for v in row]
            row[n + i] = -1.0
            rows.append(row)
            rhs.append(-b)
            basic.append(-1)  # needs artificial

    for i in range(m_eq):
        row = [float(v) for v in A_eq[i]] + [0.0] * m_ub
        b = float(b_eq[i])
        if b < 0.0:
            row = [-v for v in row]
            b = -b
        rows.append(row)
        rhs.append(b)
        basic.append(-1)

    m = len(rows)
    for i in range(m):
        if basic[i] == -1:
            art_cols.append(total_cols)
            basic[i] = total_cols
            total_cols += 1

    # Extend rows with artificial columns
    n_art = len(art_cols)
    for i in range(m):
        rows[i].extend([0.0] * n_art)
    art_set = set(art_cols)
    for idx_a, col_a in enumerate(art_cols):
        # find row with basic == col_a
        for i in range(m):
            if basic[i] == col_a:
                rows[i][col_a] = 1.0
                break

    # Build tableau: m constraint rows + 1 objective row; last col is rhs
    tab = [rows[i] + [rhs[i]] for i in range(m)]
    num_vars = total_cols

    def pivot(tab, basic, pr, pc):
        piv = tab[pr][pc]
        row_p = tab[pr]
        inv_p = 1.0 / piv
        for j in range(len(row_p)):
            row_p[j] *= inv_p
        for i in range(len(tab)):
            if i == pr:
                continue
            factor = tab[i][pc]
            if abs(factor) > 1e-15:
                row_i = tab[i]
                for j in range(len(row_p)):
                    row_i[j] -= factor * row_p[j]
        basic[pr] = pc

    def run_simplex(tab, basic, active_cols):
        for _ in range(max_iter):
            obj = tab[-1]
            # Bland's rule / steepest edge mix: pick most negative first, fallback to Bland
            pc = -1
            best_rc = -eps
            for j in active_cols:
                if obj[j] < best_rc:
                    best_rc = obj[j]
                    pc = j
            if pc == -1:
                return "optimal"
            pr = -1
            min_ratio = float("inf")
            for i in range(m):
                a = tab[i][pc]
                if a > eps:
                    ratio = tab[i][-1] / a
                    if ratio < min_ratio - 1e-12 or (abs(ratio - min_ratio) <= 1e-12 and basic[i] < basic[pr]):
                        min_ratio = ratio
                        pr = i
            if pr == -1:
                return "unbounded"
            pivot(tab, basic, pr, pc)
        return "iter_limit"

    # Phase 1: minimize sum of artificials (equivalently maximize -sum art)
    if n_art > 0:
        obj1 = [0.0] * (num_vars + 1)
        for col_a in art_cols:
            obj1[col_a] = 1.0
        for i in range(m):
            if basic[i] in art_set:
                for j in range(num_vars + 1):
                    obj1[j] -= tab[i][j]
        tab.append(obj1)
        st = run_simplex(tab, basic, list(range(num_vars)))
        if st != "optimal":
            return st, None, None
        # Check feasibility: -obj1[-1] is min sum of artificials
        if -tab[-1][-1] > 1e-6:
            return "infeasible", None, None
        # Pivot out any remaining artificials from basis if possible
        for i in range(m):
            if basic[i] in art_set:
                for j in range(n + m_ub):
                    if abs(tab[i][j]) > 1e-9:
                        pivot(tab, basic, i, j)
                        break
        tab.pop()

    # Phase 2: maximize c^T x  <=>  minimize -c^T x
    obj2 = [-float(c[j]) for j in range(n)] + [0.0] * (num_vars - n + 1)
    for i in range(m):
        bcol = basic[i]
        if bcol < n and abs(obj2[bcol]) > 1e-15:
            coef = obj2[bcol]
            for j in range(num_vars + 1):
                obj2[j] -= coef * tab[i][j]
    tab.append(obj2)
    st = run_simplex(tab, basic, list(range(n + m_ub)))
    if st != "optimal":
        return st, None, None
    x = [0.0] * n
    for i in range(m):
        if basic[i] < n:
            x[basic[i]] = max(0.0, tab[i][-1])
    opt = sum(c[j] * x[j] for j in range(n))
    return "optimal", opt, x


# ---------------------------------------------------------------------------
# Named Graphs
# ---------------------------------------------------------------------------

def circulant(n: int, steps: list[int]) -> list[list[int]]:
    g = [[0] * n for _ in range(n)]
    for i in range(n):
        for s in steps:
            g[i][(i + s) % n] = 1
    return g


def build_g6_bip() -> list[list[int]]:
    g = [[0] * 6 for _ in range(6)]
    for h in range(3):
        g[h][3 + h] = 1
        g[h][3 + (h + 1) % 3] = 1
        g[3 + (h + 2) % 3][h] = 1
    return g


def build_g8_marc() -> list[list[int]]:
    return [
        [0, 0, 1, 0, 0, 0, 0, 0],
        [0, 0, 0, 1, 0, 0, 1, 0],
        [0, 1, 0, 0, 1, 0, 0, 0],
        [1, 0, 0, 0, 0, 0, 1, 0],
        [0, 1, 0, 1, 0, 0, 1, 1],
        [1, 1, 1, 1, 0, 0, 0, 0],
        [1, 0, 0, 0, 0, 0, 0, 1],
        [1, 0, 0, 0, 0, 1, 0, 0],
    ]


def build_g9_canon() -> list[list[int]]:
    return [
        [0, 1, 0, 1, 0, 0, 1, 1, 1],
        [0, 0, 0, 0, 0, 1, 0, 0, 0],
        [0, 1, 0, 0, 1, 0, 0, 0, 0],
        [0, 1, 1, 0, 0, 0, 0, 0, 0],
        [1, 0, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 1, 0, 0, 0, 1],
        [0, 1, 1, 1, 0, 1, 0, 1, 1],
        [0, 1, 1, 1, 0, 1, 0, 0, 1],
        [0, 0, 1, 1, 0, 0, 0, 0, 0],
    ]


def build_handle_circle(r: int) -> list[list[int]]:
    m = 3 * r + 1
    n = m + 2
    adj = [[0] * n for _ in range(n)]
    for i in range(m):
        for s in range(1, r + 1):
            adj[i][(i + s) % m] = 1
    u, v = m, m + 1
    adj[u][v] = 1
    for x in [0] + list(range(2, r + 1)):
        adj[x][u] = 1
    for x in range(r + 1, 2 * r + 1):
        adj[u][x] = 1
    for x in range(r + 2, 2 * r + 1):
        adj[x][v] = 1
    for x in [1] + list(range(2 * r + 1, 3 * r + 1)):
        adj[v][x] = 1
    return adj


def build_obs6() -> list[list[int]]:
    adj = [[0] * 6 for _ in range(6)]
    for i, outs in enumerate([[4, 5], [0, 3], [0, 1], [0, 2, 5], [1, 2, 3], [1, 2, 4]]):
        for j in outs:
            adj[i][j] = 1
    return adj


G7_UNW_EB = [
    [0, 1, 0, 0, 1, 1, 1],
    [0, 0, 1, 0, 0, 0, 1],
    [0, 0, 0, 1, 0, 0, 0],
    [1, 0, 0, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, 1, 0],
    [0, 1, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 0, 0],
]

G10_G5_EB = [
    [0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 1, 0, 0, 1, 1],
    [0, 0, 0, 0, 0, 1, 1, 0, 0, 0],
    [1, 1, 1, 0, 0, 0, 1, 0, 1, 1],
    [1, 0, 0, 1, 0, 0, 1, 0, 0, 1],
    [0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    [0, 1, 0, 0, 0, 0, 0, 0, 0, 1],
    [0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
]


def enumerate_sc_c3free_noniso(n: int) -> list[list[list[int]]]:
    if n == 4:
        return [circulant(4, [1])]

    def canon(g):
        degs = [(sum(g[i]), sum(g[k][i] for k in range(n))) for i in range(n)]
        groups: dict[tuple[int, int], list[int]] = {}
        for i, d in enumerate(degs):
            groups.setdefault(d, []).append(i)
        ordered = [groups[k] for k in sorted(groups.keys())]
        best = None
        for prod in itertools.product(*(itertools.permutations(grp) for grp in ordered)):
            perm = [v for tup in prod for v in tup]
            bits = tuple(g[perm[i]][perm[j]] for i in range(n) for j in range(n))
            if best is None or bits < best:
                best = bits
        return best

    seen = set()
    out = []
    for L in range(4, n + 1):
        adj = [[0] * n for _ in range(n)]
        fixed = set()
        for i in range(L):
            u, v = i, (i + 1) % L
            adj[u][v] = 1
            fixed.add((min(u, v), max(u, v)))
        for i in range(L):
            for j in range(i + 1, L):
                fixed.add((i, j))
        free_pairs = [(i, j) for i in range(n) for j in range(i + 1, n) if (i, j) not in fixed]

        def bt(idx: int):
            if idx == len(free_pairs):
                if is_strongly_connected(adj) and directed_girth(adj) == L:
                    c = canon(adj)
                    if c not in seen:
                        seen.add(c)
                        out.append([row[:] for row in adj])
                return
            u, v = free_pairs[idx]
            bt(idx + 1)
            if not any(adj[v][k] and adj[k][u] for k in range(n)):
                adj[u][v] = 1
                bt(idx + 1)
                adj[u][v] = 0
            if not any(adj[u][k] and adj[k][v] for k in range(n)):
                adj[v][u] = 1
                bt(idx + 1)
                adj[v][u] = 0

        bt(0)
    return out


# ---------------------------------------------------------------------------
# Weak Cone LP Probing
# ---------------------------------------------------------------------------

def weak_ineq_rows(adj: list[list[int]], q: int) -> list[list[int]]:
    """Return list of rows r such that r . w >= 0 is f_q(X) >= 0 for all proper nonempty X."""
    n = len(adj)
    A = refl_mat(adj)
    Aq = bool_pow(A, q)
    a_mask = [sum((1 << j) for j in range(n) if A[i][j]) for i in range(n)]
    aq_mask = [sum((1 << j) for j in range(n) if Aq[i][j]) for i in range(n)]
    xa = [0] * (1 << n)
    xaq = [0] * (1 << n)
    seen = set()
    rows = []
    for mask in range(1, (1 << n) - 1):
        lsb = mask & -mask
        v = lsb.bit_length() - 1
        prev = mask ^ lsb
        xa[mask] = xa[prev] | a_mask[v]
        xaq[mask] = xaq[prev] | aq_mask[v]
        s1 = xa[mask] & ~mask
        sq = xaq[mask] & ~mask
        row = tuple((q if ((s1 >> j) & 1) else 0) - (1 if ((sq >> j) & 1) else 0) for j in range(n))
        if any(c != 0 for c in row) and row not in seen:
            seen.add(row)
            rows.append(list(row))
    return rows


def probe_weak_cone(adj: list[list[int]], q: int, doubly: bool = False, min_w: float = 1e-3):
    """Using LP, find w >= min_w, sum w = 1 in Weak(q, A, w) [and Weak(q, A^T, w) if doubly]:
    1) Check feasibility (is there ANY strictly positive w in the cone?).
    2) Maximize sum_i (M_q w)_i to test whether M_q w != 0 is possible!
    3) Also check whether there exists w > 0 with M_q w = 0 (tight-singleton weak)."""
    n = len(adj)
    rows = weak_ineq_rows(adj, q)
    if doubly:
        rows = rows + weak_ineq_rows(transpose_mat(adj), q)
    # Constraints: -row . w <= 0, -w_i <= -min_w, sum w = 1
    # Actually substitute y_i = w_i - min_w >= 0, so sum y_i = 1 - n*min_w,
    # row . (y + min_w) >= 0  <=>  -row . y <= min_w * sum(row)
    rem = 1.0 - n * min_w
    A_ub = [[-float(v) for v in r] for r in rows]
    b_ub = [min_w * float(sum(r)) for r in rows]
    A_eq = [[1.0] * n]
    b_eq = [rem]

    Mq = Mq_rows(adj, q)
    # Objective: maximize sum_i (M_q w)_i = c . y + const
    c_sum = [float(sum(Mq[i][j] for i in range(n))) for j in range(n)]
    st, opt_y, y = solve_lp_max(c_sum, A_ub, b_ub, A_eq, b_eq)
    if st != "optimal":
        return {"feasible": False, "status": st}
    w_max = [yi + min_w for yi in y]
    sum_Mq = sum(sum(Mq[i][j] * w_max[j] for j in range(n)) for i in range(n))

    # Also test tight singleton M_q w = 0
    A_eq_tight = A_eq + [[float(v) for v in Mq[i]] for i in range(n)]
    b_eq_tight = b_eq + [-min_w * float(sum(Mq[i])) for i in range(n)]
    st_t, _, y_t = solve_lp_max([0.0] * n, A_ub, b_ub, A_eq_tight, b_eq_tight)
    w_tight = [yi + min_w for yi in y_t] if st_t == "optimal" else None
    return {
        "feasible": True,
        "max_sum_Mq": sum_Mq,
        "w_max": w_max,
        "tight_feasible": (st_t == "optimal"),
        "w_tight": w_tight,
    }


def main():
    print("=" * 76)
    print("W4-M3 PROBE 1: INSTANT OBSTRUCTION, HALL-CIRC BRIDGE, & SC WEAK CONES")
    print("=" * 76)

    # ------------------------------------------------------------------
    # PART 0: Verify C_4 + source(4 -> {0, 1}) at w = [1, 1, 1, 1, 1]
    # ------------------------------------------------------------------
    c4_src = [[0] * 5 for _ in range(5)]
    for i in range(4):
        c4_src[i][(i + 1) % 4] = 1
    c4_src[4][0] = 1
    c4_src[4][1] = 1
    w5 = [1, 1, 1, 1, 1]
    wk_ok, wk_min, wk_X = check_weak_all_subsets(c4_src, w5, 3)
    wkT_ok, wkT_min, wkT_X = check_weak_all_subsets(transpose_mat(c4_src), w5, 3)
    hc_ok, hc_def, hc_Z = check_hall_circ(c4_src, w5)
    sdU_ok, sdU_val, sdU_U = check_weak_sd_univ(c4_src, w5)
    sdM_ok, sdM_val, sdM_U = check_weak_sd_M(c4_src, w5)
    Mq = Mq_rows(c4_src, 3)
    M3w = [sum(Mq[i][j] * w5[j] for j in range(5)) for i in range(5)]
    print("\n[PART 0] C_4 + source(4 -> {0, 1}), w = [1,1,1,1,1]:")
    print(f"  girth={directed_girth(c4_src)}, SC={is_strongly_connected(c4_src)}")
    print(f"  Weak(3, A, w) = {wk_ok} (min f_3 = {wk_min} at X={wk_X})")
    print(f"  Weak(3, A^T, w) = {wkT_ok} (min f_3^T = {wkT_min} at X={wkT_X})")
    print(f"  M_3 w = {M3w}, w^T M_3 w = {sum(w5[i]*M3w[i] for i in range(5))}")
    print(f"  Hall-Circ(A, w) = {hc_ok} (deficit={hc_def} at Z={hc_Z})")
    print(f"  Weak-SD Univ (w/W in P_univ) = {sdU_ok} (max sum w_i univ_i = {sdU_val}, |U|={len(sdU_U) if sdU_U else 0})")
    print(f"  Weak-SD (M) (w/W closes M)   = {sdM_ok} (max sum w_i pay_i  = {sdM_val}, |U|={len(sdM_U) if sdM_U else 0})")
    if sdU_U:
        assert eval_univ_weighted_sum(c4_src, w5, sdU_U) == sdU_val
    if sdM_U:
        assert eval_M_weighted_sum(c4_src, w5, sdM_U) == sdM_val

    # ------------------------------------------------------------------
    # PART 1: EXACT BRIDGE TEST: w/W in P_univ(A, w)  <==>  Hall-Circ(A, w) ???
    # ------------------------------------------------------------------
    print("\n[PART 1] TESTING BRIDGE: (w/W in P_univ(A, w))  vs  Hall-Circ(A, w):")
    # 1A: Exhaustive ALL oriented digraphs on n = 3 (3^3 = 27) and n = 4 (3^6 = 729)
    #     with both uniform w = 1^n AND 5 random integer weights!
    rng = random.Random(20270102)
    for n in [3, 4]:
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        cnt_tot = 0
        cnt_univ_yes_hc_no = 0
        cnt_univ_no_hc_yes = 0
        cnt_both_yes = 0
        cnt_both_no = 0
        ex_univ_no_hc_yes = None
        ex_univ_yes_hc_no = None
        for choices in itertools.product((0, 1, 2), repeat=len(pairs)):
            adj = [[0] * n for _ in range(n)]
            for (u, v), ch in zip(pairs, choices):
                if ch == 1:
                    adj[u][v] = 1
                elif ch == 2:
                    adj[v][u] = 1
            w_list = [[1] * n] + [[rng.randint(1, 7) for _ in range(n)] for _ in range(3)]
            for w in w_list:
                cnt_tot += 1
                u_ok, u_val, _ = check_weak_sd_univ(adj, w)
                hc_ok, hc_def, hc_Z = check_hall_circ(adj, w)
                if u_ok and not hc_ok:
                    cnt_univ_yes_hc_no += 1
                    if ex_univ_yes_hc_no is None:
                        ex_univ_yes_hc_no = (adj, w, hc_Z, hc_def)
                elif (not u_ok) and hc_ok:
                    cnt_univ_no_hc_yes += 1
                    if ex_univ_no_hc_yes is None:
                        ex_univ_no_hc_yes = (adj, w, u_val)
                elif u_ok and hc_ok:
                    cnt_both_yes += 1
                else:
                    cnt_both_no += 1
        print(f"  Oriented n={n} ({cnt_tot} (A,w) pairs): both_YES={cnt_both_yes}, both_NO={cnt_both_no}, "
              f"Univ=>HC_FAIL={cnt_univ_yes_hc_no}, HC=>Univ_FAIL={cnt_univ_no_hc_yes}")
        if ex_univ_yes_hc_no:
            print(f"    EXAMPLE Univ=YES, HC=NO: adj={ex_univ_yes_hc_no[0]}, w={ex_univ_yes_hc_no[1]}, bad_Z={ex_univ_yes_hc_no[2]}")
        if ex_univ_no_hc_yes:
            print(f"    EXAMPLE HC=YES, Univ=NO: adj={ex_univ_no_hc_yes[0]}, w={ex_univ_no_hc_yes[1]}, max_univ={ex_univ_no_hc_yes[2]}")

    # 1B: Arbitrary reflexive WITH digons on n = 3 (4^3 = 64) and n = 4 (4^6 = 4096, uniform w)
    for n in [3, 4]:
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        cnt_tot = 0
        cnt_u_not_hc = 0
        cnt_hc_not_u = 0
        ex_u_not_hc = None
        for choices in itertools.product((0, 1, 2, 3), repeat=len(pairs)):
            adj = [[0] * n for _ in range(n)]
            for (u, v), ch in zip(pairs, choices):
                if ch in (1, 3):
                    adj[u][v] = 1
                if ch in (2, 3):
                    adj[v][u] = 1
            w = [1] * n
            cnt_tot += 1
            u_ok, _, _ = check_weak_sd_univ(adj, w)
            hc_ok, hc_def, hc_Z = check_hall_circ(adj, w)
            if u_ok and not hc_ok:
                cnt_u_not_hc += 1
                if ex_u_not_hc is None:
                    ex_u_not_hc = (adj, w, hc_Z, hc_def)
            elif (not u_ok) and hc_ok:
                cnt_hc_not_u += 1
        print(f"  Arbitrary-Reflexive(digons) n={n} ({cnt_tot} graphs, w=1): Univ=>HC_FAIL={cnt_u_not_hc}, HC=>Univ_FAIL={cnt_hc_not_u}")
        if ex_u_not_hc:
            print(f"    EXAMPLE(digons) Univ=YES, HC=NO: adj={ex_u_not_hc[0]}, bad_Z={ex_u_not_hc[2]}")

    # 1C: Random oriented n = 5, 6, 7, 8 with random weights
    for n in [5, 6, 7, 8]:
        u_not_hc = 0
        hc_not_u = 0
        both_y = 0
        both_n = 0
        for trial in range(500):
            p_edge = rng.choice([0.3, 0.5, 0.7, 1.0])
            adj = [[0] * n for _ in range(n)]
            for i in range(n):
                for j in range(i + 1, n):
                    if rng.random() < p_edge:
                        if rng.random() < 0.5:
                            adj[i][j] = 1
                        else:
                            adj[j][i] = 1
            w = [1] * n if trial < 200 else [rng.randint(1, 9) for _ in range(n)]
            u_ok, _, _ = check_weak_sd_univ(adj, w)
            hc_ok, _, _ = check_hall_circ(adj, w)
            if u_ok and not hc_ok:
                u_not_hc += 1
            elif (not u_ok) and hc_ok:
                hc_not_u += 1
            elif u_ok:
                both_y += 1
            else:
                both_n += 1
        print(f"  Random Oriented n={n} (500 trials): both_YES={both_y}, both_NO={both_n}, "
              f"Univ=>HC_FAIL={u_not_hc}, HC=>Univ_FAIL={hc_not_u}")

    # 1D: Named graphs Hall-Circ vs Weak-SD Univ vs Weak-SD (M)
    print("\n[PART 1D] NAMED GRAPHS: Hall-Circ vs Weak-SD Univ vs Weak-SD (M):")
    named_tests = [
        ("C_4, w=1", circulant(4, [1]), [1]*4),
        ("C_5, w=1", circulant(5, [1]), [1]*5),
        ("G6_bip, w=1^6", build_g6_bip(), [1]*6),
        ("G6_bip, w=[1,1,1,2,2,2]", build_g6_bip(), [1,1,1,2,2,2]),
        ("G6_bip, w=[2,2,2,1,1,1]", build_g6_bip(), [2,2,2,1,1,1]),
        ("obs6, w=1^6", build_obs6(), [1]*6),
        ("G7_unw_eb, w=1^7", G7_UNW_EB, [1]*7),
        ("G8_marc, w=1^8", build_g8_marc(), [1]*8),
        ("R_8=C_8(1,3), w=1^8", circulant(8, [1, 3]), [1]*8),
        ("H_2, w=1^9", build_handle_circle(2), [1]*9),
        ("G_9, w=1^9", build_g9_canon(), [1]*9),
        ("G_9, w_eb", build_g9_canon(), [1,4,1,1,4,1,1,1,2]),
        ("G10_g5_eb, w=1^10", G10_G5_EB, [1]*10),
        ("G10_g5_eb, w_eb", G10_G5_EB, [5,1,1,1,1,7,10,1,1,5]),
        ("N_3=C_11(1,2,4), w=1^11", circulant(11, [1,2,4]), [1]*11),
    ]
    for name, adj, w in named_tests:
        hc_ok, hc_def, hc_Z = check_hall_circ(adj, w)
        u_ok, u_val, _ = check_weak_sd_univ(adj, w)
        g = directed_girth(adj)
        if g >= 4:
            m_ok, m_val, _ = check_weak_sd_M(adj, w)
        else:
            m_ok, m_val = None, None
        print(f"  {name:28s}: g={g:2d} | Hall-Circ={str(hc_ok):5s}(def={hc_def}) | "
              f"P_univ={str(u_ok):5s}(val={u_val}) | (M)={str(m_ok):5s}(val={m_val})")

    # ------------------------------------------------------------------
    # PART 2: Exhaustive ALL 80 SC C_3-free digraphs n = 4, 5, 6!
    # ------------------------------------------------------------------
    print("\n[PART 2] EXHAUSTIVE ALL 80 SC C_3-FREE DIGRAPHS (n = 4, 5, 6):")
    for n in [4, 5, 6]:
        graphs = enumerate_sc_c3free_noniso(n)
        cnt_weak_feas = 0
        cnt_weak_Mq_pos = 0
        cnt_dw_feas = 0
        cnt_dw_Mq_pos = 0
        cnt_tight_feas = 0
        cnt_unw_hc_yes = 0
        cnt_unw_hc_yes_univ_no = 0
        cnt_unw_hc_yes_M_no = 0
        cnt_unw_univ_yes_hc_no = 0
        for gidx, adj in enumerate(graphs):
            w1 = [1] * n
            hc_ok, _, _ = check_hall_circ(adj, w1)
            u_ok, _, _ = check_weak_sd_univ(adj, w1)
            m_ok, _, _ = check_weak_sd_M(adj, w1)
            if hc_ok:
                cnt_unw_hc_yes += 1
                if not u_ok:
                    cnt_unw_hc_yes_univ_no += 1
                if not m_ok:
                    cnt_unw_hc_yes_M_no += 1
            if u_ok and not hc_ok:
                cnt_unw_univ_yes_hc_no += 1

            res_w = probe_weak_cone(adj, 3, doubly=False)
            if res_w["feasible"]:
                cnt_weak_feas += 1
                if res_w["max_sum_Mq"] > 1e-6:
                    cnt_weak_Mq_pos += 1
                    print(f"    [HIT SC WEAK M_3 w > 0!] n={n} idx={gidx} max_sum_Mq={res_w['max_sum_Mq']:.6f} "
                          f"w={[round(x, 4) for x in res_w['w_max']]}")
                if res_w["tight_feasible"]:
                    cnt_tight_feas += 1
            res_dw = probe_weak_cone(adj, 3, doubly=True)
            if res_dw["feasible"]:
                cnt_dw_feas += 1
                if res_dw["max_sum_Mq"] > 1e-6:
                    cnt_dw_Mq_pos += 1
                    print(f"    [HIT DOUBLY-WEAK M_3 w > 0!] n={n} idx={gidx} max_sum_Mq={res_dw['max_sum_Mq']:.6f} "
                          f"w={[round(x, 4) for x in res_dw['w_max']]}")
        print(f"  n={n} ({len(graphs)} SC C_3-free): "
              f"unw_HC={cnt_unw_hc_yes} (HC=>U fail:{cnt_unw_hc_yes_univ_no}, HC=>M fail:{cnt_unw_hc_yes_M_no}, U=>HC fail:{cnt_unw_univ_yes_hc_no}) | "
              f"Weak(w>0)={cnt_weak_feas} (Mq>0:{cnt_weak_Mq_pos}, tight:{cnt_tight_feas}) | "
              f"DoublyWeak(w>0)={cnt_dw_feas} (Mq>0:{cnt_dw_Mq_pos})")


if __name__ == "__main__":
    main()
