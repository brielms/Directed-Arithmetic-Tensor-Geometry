#!/usr/bin/env python3
r"""DATG Core v8 — Strike S10 Exact Zero-Float Verification Suite (`s10_verify_exact.py`).

100% pure Python stdlib, AST-verified:
  - 0 float / complex literals, 0 float() / complex() calls
  - 0 raw `/` or `/=` division operators (uses `fractions.Fraction(a, b)` or `//`)
  - 0 warnings under `python3 -u -B -W error`, 0 `__pycache__` artifacts

Independently verifies ALL 8 Theorems, ALL 3 Sharp Separations, and ALL 3 Exact
Polynomial Interval Refutations proved in `cloud_core_v7/scripts/s10_notes.md`:
  - Suite 1A: Theorem 1.1 (`frac_kp_cover_coupled_half_qk` + sharp n=4 `D_4^{chord}` separation)
  - Suite 1B: Theorem 1.2 (`source_peeling_coupled_half_qk` + `nt_unified_s_hit_clean_es_qk`)
  - Suite 1C: Theorem 1.3 (`noHaven3_vecChi_le_two_and_es_qk` + sharp `K_3^{bidir}` witness)
  - Suite 1D: Theorem 1.4 (`bidirectedClique_kpDeletion_hasHalfCovGe_half` all-r + `D_6^{arc}` sep)
  - Suite 2A: Theorem 2.1 (Saturated C_3-free collapse, Boundary-Sum, Max-Flow iff,
                           and exact Fraction polynomial interval refutations of `(x, y)`
                           on `H_2`, `G8_marc`, and full-support non-saturated `N_7^{ns}`)
  - Suite 2B: Theorem 2.2 (6-line Bipartite real-weighted CH(3) + 4-line K_3-free Perfect-Square
                           Mantel CH(3) on Grotzsch, Mycielski M_5, R_8, C_5)
  - Suite 2C: Theorem 2.3 (Bipartite semicomplete arc-cancellation cert + `CircBip_{2k-1}`
                           all-k all-r closure with exact sharp crossover at r = 2)
  - Suite 2D: Theorem 2.4 (`U_asym <= F` arbitrary-diameter 3/4/5 closed-form AsymDomHallFlowCert)
"""

from collections import deque
from fractions import Fraction
import itertools
import random
import time

ZERO = Fraction(0, 1)
ONE = Fraction(1, 1)
TWO = Fraction(2, 1)
HALF = Fraction(1, 2)
THIRD = Fraction(1, 3)


def fdiv(a: Fraction, b: Fraction) -> Fraction:
    """Exact Fraction division without using the raw `/` operator."""
    assert b != ZERO, "Division by zero in fdiv"
    return Fraction(a, b)


# ============================================================================
# Core Exact Primitives: Simplex, Dinic Max-Flow, Polynomial Interval Arith
# ============================================================================

def exact_zero_sum_game(mat: list[list[Fraction]]) -> tuple[Fraction, list[Fraction], list[Fraction]]:
    """Exact Fraction 1-phase shifted-matrix Simplex for zero-sum matrix games.

    Computes:
      val = max_{y in Delta_m} min_i (M y)_i = min_{x in Delta_r} max_j (x^T M)_j
    where M is r x m. Internally self-certifies primal-dual optimality in exact Q.
    """
    r = len(mat)
    m = len(mat[0])
    min_e = min(mat[i][j] for i in range(r) for j in range(m))
    shift = ONE - min_e if min_e <= ZERO else ZERO

    cols = r + m + 1
    tab = [[ZERO] * cols for _ in range(m + 1)]
    for j in range(m):
        for i in range(r):
            tab[j][i] = mat[i][j] + shift
        tab[j][r + j] = ONE
        tab[j][cols - 1] = ONE
    for i in range(r):
        tab[m][i] = -ONE
    basis = [r + j for j in range(m)]

    for _ in range(20000):
        piv_c = -1
        for c_idx in range(r + m):
            if tab[m][c_idx] < ZERO:
                piv_c = c_idx
                break
        if piv_c == -1:
            break
        piv_r = -1
        best_ratio = None
        for row in range(m):
            a = tab[row][piv_c]
            if a > ZERO:
                ratio = fdiv(tab[row][cols - 1], a)
                if best_ratio is None or ratio < best_ratio or (
                    ratio == best_ratio and basis[row] < basis[piv_r]
                ):
                    best_ratio = ratio
                    piv_r = row
        assert piv_r != -1, "Unbounded simplex tableau"
        pv = tab[piv_r][piv_c]
        inv_pv = fdiv(ONE, pv)
        row_p = tab[piv_r]
        for k in range(cols):
            row_p[k] = row_p[k] * inv_pv
        for row in range(m + 1):
            if row != piv_r:
                f = tab[row][piv_c]
                if f != ZERO:
                    tr = tab[row]
                    for k in range(cols):
                        tr[k] = tr[k] - f * row_p[k]
        basis[piv_r] = piv_c
    else:
        raise RuntimeError("Simplex did not converge within iteration budget")

    opt_dual = tab[m][cols - 1]
    assert opt_dual > ZERO
    val = fdiv(ONE, opt_dual) - shift
    y = [fdiv(tab[m][r + j], opt_dual) for j in range(m)]
    v = [ZERO] * r
    for row in range(m):
        if basis[row] < r:
            v[basis[row]] = tab[row][cols - 1]
    x = [fdiv(vi, opt_dual) for vi in v]

    # Exact primal-dual saddle self-certification
    assert sum(x) == ONE and all(xi >= ZERO for xi in x)
    assert sum(y) == ONE and all(yj >= ZERO for yj in y)
    min_my = min(sum(mat[i][j] * y[j] for j in range(m)) for i in range(r))
    max_xm = max(sum(x[i] * mat[i][j] for i in range(r)) for j in range(m))
    assert min_my == val and max_xm == val, f"Saddle mismatch: {min_my} vs {val} vs {max_xm}"
    return val, x, y


class ExactDinic:
    """100% exact Fraction Dinic max-flow with edge-flow extraction and min-cut."""

    def __init__(self, n: int):
        self.n = n
        self.adj: list[list[list]] = [[] for _ in range(n)]

    def add_edge(self, u: int, v: int, cap: Fraction) -> tuple[int, int]:
        iu = len(self.adj[u])
        iv = len(self.adj[v])
        self.adj[u].append([v, cap, iv, cap])  # [to, rem_cap, rev_idx, orig_cap]
        self.adj[v].append([u, ZERO, iu, ZERO])
        return u, iu

    def max_flow(self, s: int, t: int, inf_cap: Fraction) -> Fraction:
        flow = ZERO
        n = self.n
        adj = self.adj
        while True:
            level = [-1] * n
            level[s] = 0
            q = deque([s])
            while q:
                u = q.popleft()
                for e in adj[u]:
                    if e[1] > ZERO and level[e[0]] < 0:
                        level[e[0]] = level[u] + 1
                        q.append(e[0])
            if level[t] < 0:
                break
            it = [0] * n

            def dfs(u: int, pushed: Fraction) -> Fraction:
                if u == t:
                    return pushed
                while it[u] < len(adj[u]):
                    e = adj[u][it[u]]
                    v, cap, rev = e[0], e[1], e[2]
                    if cap > ZERO and level[v] == level[u] + 1:
                        nxt = pushed if pushed < cap else cap
                        tr = dfs(v, nxt)
                        if tr > ZERO:
                            e[1] = e[1] - tr
                            adj[v][rev][1] = adj[v][rev][1] + tr
                            return tr
                    it[u] += 1
                return ZERO

            while True:
                pushed = dfs(s, inf_cap)
                if pushed == ZERO:
                    break
                flow = flow + pushed
        return flow

    def edge_flow(self, u: int, idx: int) -> Fraction:
        e = self.adj[u][idx]
        return e[3] - e[1]

    def reachable_from(self, s: int) -> set[int]:
        seen = {s}
        q = deque([s])
        while q:
            u = q.popleft()
            for e in self.adj[u]:
                if e[1] > ZERO and e[0] not in seen:
                    seen.add(e[0])
                    q.append(e[0])
        return seen


def exact_det_frac(mat: list[list[Fraction]]) -> Fraction:
    """Exact Fraction Gaussian elimination determinant."""
    m = len(mat)
    if m == 0:
        return ONE
    a = [row[:] for row in mat]
    det = ONE
    for c in range(m):
        pr = -1
        for i in range(c, m):
            if a[i][c] != ZERO:
                pr = i
                break
        if pr == -1:
            return ZERO
        if pr != c:
            a[c], a[pr] = a[pr], a[c]
            det = -det
        pv = a[c][c]
        det = det * pv
        inv = fdiv(ONE, pv)
        for i in range(c + 1, m):
            if a[i][c] != ZERO:
                f = a[i][c] * inv
                for j in range(c, m):
                    a[i][j] = a[i][j] - f * a[c][j]
    return det


def poly_trim(p: list[Fraction]) -> list[Fraction]:
    res = list(p)
    while len(res) > 1 and res[-1] == ZERO:
        res.pop()
    return res


def poly_add(p: list[Fraction], q: list[Fraction]) -> list[Fraction]:
    m = max(len(p), len(q))
    res = [ZERO] * m
    for i, c in enumerate(p):
        res[i] = res[i] + c
    for i, c in enumerate(q):
        res[i] = res[i] + c
    return poly_trim(res)


def poly_sub(p: list[Fraction], q: list[Fraction]) -> list[Fraction]:
    m = max(len(p), len(q))
    res = [ZERO] * m
    for i, c in enumerate(p):
        res[i] = res[i] + c
    for i, c in enumerate(q):
        res[i] = res[i] - c
    return poly_trim(res)


def poly_mul(p: list[Fraction], q: list[Fraction]) -> list[Fraction]:
    res = [ZERO] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a == ZERO:
            continue
        for j, b in enumerate(q):
            res[i + j] = res[i + j] + a * b
    return poly_trim(res)


def poly_scale(p: list[Fraction], s: Fraction) -> list[Fraction]:
    return poly_trim([c * s for c in p])


def poly_rem(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    """Exact polynomial remainder a(x) mod b(x) over Q[x]."""
    rem = poly_trim(a)
    div = poly_trim(b)
    assert div[-1] != ZERO
    db = len(div) - 1
    lead = div[-1]
    while len(rem) - 1 >= db and not (len(rem) == 1 and rem[0] == ZERO):
        coef = fdiv(rem[-1], lead)
        shift = (len(rem) - 1) - db
        for k, c in enumerate(div):
            rem[shift + k] = rem[shift + k] - coef * c
        rem = poly_trim(rem)
    return rem


def poly_eval(p: list[Fraction], x: Fraction) -> Fraction:
    acc = ZERO
    for c in reversed(p):
        acc = acc * x + c
    return acc


def poly_interval_bounds(p: list[Fraction], lo: Fraction, hi: Fraction) -> tuple[Fraction, Fraction]:
    """Exact rigorous lower/upper bounds for p(alpha) on [lo, hi] with 0 <= lo <= hi."""
    assert ZERO <= lo <= hi
    plo = ZERO
    phi = ZERO
    pow_lo = ONE
    pow_hi = ONE
    for c in p:
        if c >= ZERO:
            plo = plo + c * pow_lo
            phi = phi + c * pow_hi
        else:
            plo = plo + c * pow_hi
            phi = phi + c * pow_lo
        pow_lo = pow_lo * lo
        pow_hi = pow_hi * hi
    return plo, phi


def poly_interpolate_ints(ys: list[Fraction]) -> list[Fraction]:
    """Exact Lagrange interpolation over Q[x] through (0, ys[0]), ..., (d, ys[d])."""
    m = len(ys)
    res = [ZERO] * m
    for i in range(m):
        basis = [ONE]
        denom = ONE
        for j in range(m):
            if j == i:
                continue
            basis = poly_mul(basis, [Fraction(-j, 1), ONE])
            denom = denom * Fraction(i - j, 1)
        scale = fdiv(ys[i], denom)
        res = poly_add(res, poly_scale(basis, scale))
    return poly_trim(res)


def bisect_poly_root(p: list[Fraction], lo: Fraction, hi: Fraction, steps: int) -> tuple[Fraction, Fraction]:
    """Exact Fraction bisection shrinking a sign-changing root bracket by 2^{-steps}."""
    vlo = poly_eval(p, lo)
    vhi = poly_eval(p, hi)
    assert vlo * vhi < ZERO, "Initial bracket does not strictly straddle a root"
    for _ in range(steps):
        mid = (lo + hi) * HALF
        vm = poly_eval(p, mid)
        assert vm != ZERO, "Exact rational root encountered"
        if vlo * vm < ZERO:
            hi = mid
            vhi = vm
        else:
            lo = mid
            vlo = vm
    assert poly_eval(p, lo) * poly_eval(p, hi) < ZERO
    return lo, hi


# ============================================================================
# Digraph Helpers (ES-QK, Kernels, SCCs, Directed Haven, CH(3) / AsymDom)
# ============================================================================

def adj_from_arcs(n: int, arcs: list[tuple[int, int]]) -> list[list[int]]:
    adj = [[0] * n for _ in range(n)]
    for u, v in arcs:
        assert u != v, "Digraph must be loopless"
        adj[u][v] = 1
    return adj


def is_sink_free(adj: list[list[int]]) -> bool:
    n = len(adj)
    return all(any(adj[u][v] for v in range(n)) for u in range(n))


def closed_in_nbrs(adj: list[list[int]], s_set: set[int]) -> set[int]:
    n = len(adj)
    res = set(s_set)
    for u in range(n):
        if any(adj[u][v] for v in s_set):
            res.add(u)
    return res


def is_indep(adj: list[list[int]], s_set: set[int]) -> bool:
    for u in s_set:
        for v in s_set:
            if adj[u][v]:
                return False
    return True


def is_qk(adj: list[list[int]], q_set: set[int]) -> bool:
    n = len(adj)
    if not is_indep(adj, q_set):
        return False
    n1 = closed_in_nbrs(adj, q_set)
    n2 = closed_in_nbrs(adj, n1)
    return len(n2) == n


def half_credit(adj: list[list[int]], q_set: set[int], v: int) -> Fraction:
    if v in q_set:
        return HALF
    if any(adj[v][q] for q in q_set):
        return ONE
    return ZERO


def all_qks(adj: list[list[int]]) -> list[frozenset[int]]:
    """Exhaustive exact list of all 2-quasi-kernels (for small n <= 10)."""
    n = len(adj)
    res: list[frozenset[int]] = []
    for mask in range(1, 1 << n):
        q = {i for i in range(n) if (mask >> i) & 1}
        if is_qk(adj, q):
            res.append(frozenset(q))
    return res


def all_kernels_on(adj: list[list[int]], u_set: set[int]) -> list[frozenset[int]]:
    """Exhaustive exact list of all 1-kernels of D[u_set] (for small |u_set|)."""
    verts = sorted(u_set)
    k = len(verts)
    res: list[frozenset[int]] = []
    if k == 0:
        return [frozenset()]
    for mask in range(1, 1 << k):
        s = {verts[i] for i in range(k) if (mask >> i) & 1}
        if not is_indep(adj, s):
            continue
        if all((v in s) or any(adj[v][q] for q in s) for v in verts):
            res.append(frozenset(s))
    return res


def find_1kernel(adj: list[list[int]], u_set: set[int]) -> set[int] | None:
    """Exact backtracking 1-kernel finder on induced subdigraph D[u_set]."""
    verts = sorted(u_set)
    if not verts:
        return set()
    def solve2(to_absorb: set[int], allowed: set[int], chosen: set[int]) -> set[int] | None:
        if not to_absorb:
            return chosen
        # Pick v in to_absorb minimizing number of allowed absorbers in N^-[v] intersect allowed
        best_v = -1
        best_cands: list[int] | None = None
        for v in to_absorb:
            cands = ([v] if v in allowed else []) + [y for y in allowed if adj[v][y]]
            if not cands:
                return None
            if best_cands is None or len(cands) < len(best_cands):
                best_cands = cands
                best_v = v
                if len(best_cands) == 1:
                    break
        assert best_cands is not None and best_v != -1
        for c in best_cands:
            n_in_c = {x for x in to_absorb if x == c or adj[x][c]}
            forbid_c = {x for x in allowed if x == c or adj[x][c] or adj[c][x]}
            ans = solve2(to_absorb - n_in_c, allowed - forbid_c, chosen | {c})
            if ans is not None:
                return ans
        return None

    return solve2(set(verts), set(verts), set())


def is_kernel_perfect_on(adj: list[list[int]], u_set: set[int]) -> bool:
    """Exact check that every nonempty subset of u_set has a 1-kernel."""
    verts = sorted(u_set)
    k = len(verts)
    for mask in range(1, 1 << k):
        sub = {verts[i] for i in range(k) if (mask >> i) & 1}
        if find_1kernel(adj, sub) is None:
            return False
    return True


def chvatal_lovasz_qk(adj: list[list[int]], u_set: set[int]) -> set[int]:
    """Exact recursive Chvatal-Lovasz 2-quasi-kernel constructor on D[u_set]."""
    if not u_set:
        return set()
    x = min(u_set)
    rem = {v for v in u_set if v != x and not adj[v][x]}
    q_sub = chvatal_lovasz_qk(adj, rem)
    if any(adj[x][q] or adj[q][x] for q in q_sub):
        # If x -> q then x is 1-absorbed; if q -> x then Wait: CL removes N^-[x] so no v in rem has v -> x!
        # Only x -> q can happen! If x -> q, x is already 1-absorbed by q_sub.
        return q_sub
    return q_sub | {x}


def target_lemma_qk(adj: list[list[int]], t_set: set[int]) -> set[int]:
    """Kernel-Perfect Target Lemma: returns Q in QK(D) with T <= N^-[Q] and Q cap (N^-(T) - T) = empty."""
    n = len(adj)
    n_in_t = closed_in_nbrs(adj, t_set)
    u_set = set(range(n)) - n_in_t
    q_u = chvatal_lovasz_qk(adj, u_set)
    t_rem = {v for v in t_set if not any(adj[v][q] for q in q_u)}
    k_prime = find_1kernel(adj, t_rem)
    assert k_prime is not None, "Target set T must be kernel-perfect"
    q = q_u | k_prime
    assert is_qk(adj, q)
    assert t_set.issubset(closed_in_nbrs(adj, q))
    assert not (q & (n_in_t - t_set))
    return q


def sccs_on(adj: list[list[int]], subset: set[int]) -> list[frozenset[int]]:
    """Kosaraju SCCs of induced subdigraph D[subset]."""
    visited: set[int] = set()
    order: list[int] = []
    verts = sorted(subset)

    for v in verts:
        if v in visited:
            continue
        stack: list[tuple[int, int]] = [(v, 0)]
        visited.add(v)
        while stack:
            u, state = stack.pop()
            if state == 1:
                order.append(u)
                continue
            stack.append((u, 1))
            for w in verts:
                if adj[u][w] and w not in visited:
                    visited.add(w)
                    stack.append((w, 0))

    visited.clear()
    comps: list[frozenset[int]] = []
    for v in reversed(order):
        if v in visited:
            continue
        comp = {v}
        visited.add(v)
        stack2 = [v]
        while stack2:
            u = stack2.pop()
            for w in verts:
                if adj[w][u] and w not in visited:
                    visited.add(w)
                    comp.add(w)
                    stack2.append(w)
        comps.append(frozenset(comp))
    return comps


def is_acyclic_on(adj: list[list[int]], subset: set[int]) -> bool:
    """Exact acyclicity check on D[subset] via Kahn's algorithm."""
    indeg = {v: sum(1 for u in subset if adj[u][v]) for v in subset}
    q = deque([v for v in subset if indeg[v] == 0])
    seen = 0
    while q:
        u = q.popleft()
        seen += 1
        for v in subset:
            if adj[u][v]:
                indeg[v] -= 1
                if indeg[v] == 0:
                    q.append(v)
    return seen == len(subset)


def has_directed_haven_3(adj: list[list[int]]) -> bool:
    """Exact checker for HasDirectedHaven(D, 3).

    A haven of order 3 exists iff some SCC C0 of D (|C0| >= 3) admits a choice
    of one SCC h({v}) of D[C0 - {v}] for each v in C0 such that all h({v})
    pairwise intersect.
    """
    n = len(adj)
    for c0 in sccs_on(adj, set(range(n))):
        if len(c0) < 3:
            continue
        verts = sorted(c0)
        opts = [sccs_on(adj, set(c0) - {v}) for v in verts]
        # Order variables by fewest SCC options for instant pruning
        idx_order = sorted(range(len(verts)), key=lambda i: len(opts[i]))
        chosen: list[frozenset[int] | None] = [None] * len(verts)

        def backtrack(pos: int) -> bool:
            if pos == len(verts):
                return True
            vi = idx_order[pos]
            for cand in opts[vi]:
                ok = True
                for prev_pos in range(pos):
                    pj = idx_order[prev_pos]
                    prev_c = chosen[pj]
                    assert prev_c is not None
                    if cand.isdisjoint(prev_c):
                        ok = False
                        break
                if ok:
                    chosen[vi] = cand
                    if backtrack(pos + 1):
                        return True
                    chosen[vi] = None
            return False

        if backtrack(0):
            return True
    return False


def get_dists(adj: list[list[int]]) -> list[list[int]]:
    n = len(adj)
    inf = n + 10
    dist = [[inf] * n for _ in range(n)]
    for s in range(n):
        dist[s][s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for v in range(n):
                if adj[u][v] and dist[s][v] == inf:
                    dist[s][v] = dist[s][u] + 1
                    q.append(v)
    return dist


def is_c3_free(adj: list[list[int]]) -> bool:
    n = len(adj)
    for i in range(n):
        if adj[i][i]:
            return False
        for j in range(n):
            if adj[i][j] and adj[j][i]:
                return False
            if adj[i][j]:
                for k in range(n):
                    if adj[j][k] and adj[k][i]:
                        return False
    return True


def is_saturated_c3_free(adj: list[list[int]]) -> bool:
    if not is_c3_free(adj):
        return False
    n = len(adj)
    for i in range(n):
        for j in range(n):
            if i != j and not adj[i][j] and not adj[j][i]:
                if not any(adj[i][k] and adj[k][j] for k in range(n)):
                    return False
                if not any(adj[j][k] and adj[k][i] for k in range(n)):
                    return False
    return True


# ============================================================================
# Exact AsymDomUnivCFZ Submodular Box+Plank & Explicit HallFlowCert Verifier
# ============================================================================

def asymdom_sets(adj: list[list[int]]):
    """Return exact (E_asym, F, C_asym, U_asym, Gamma_sym) for reflexive closure A of adj."""
    n = len(adj)
    e_asym = [(i, j) for i in range(n) for j in range(n) if i != j and adj[i][j] and not adj[j][i]]
    f_pairs = [(i, j) for i in range(n) for j in range(n) if i != j and not adj[i][j] and not adj[j][i]]
    non_arcs = [(i, j) for i in range(n) for j in range(n) if i != j and not adj[i][j]]
    c_asym: list[tuple[int, int]] = []
    u_asym: list[tuple[int, int]] = []
    for i, k in non_arcs:
        covered = any(
            (i == x or adj[i][x]) and (x == k or adj[x][k]) and (
                (i != x and adj[i][x] and not adj[x][i]) or (x != k and adj[x][k] and not adj[k][x])
            )
            for x in range(n)
        )
        if covered:
            c_asym.append((i, k))
        else:
            u_asym.append((i, k))

    f_set = set(f_pairs)
    gamma_sym: dict[tuple[int, int], list[tuple[int, int]]] = {}
    for i, k in u_asym:
        g_list: set[tuple[int, int]] = set()
        # Type 1: (x, k) in F with A(i, x)
        for x in range(n):
            if (i == x or adj[i][x]) and (x, k) in f_set:
                g_list.add((x, k))
        # Type 2: (i, y) in F with A(y, k)
        for y in range(n):
            if (i, y) in f_set and (y == k or adj[y][k]):
                g_list.add((i, y))
        gamma_sym[(i, k)] = sorted(g_list)
    return e_asym, f_pairs, c_asym, u_asym, gamma_sym


def exact_asymdom_slack(
    adj: list[list[int]], w: list[Fraction], p: list[Fraction]
) -> tuple[Fraction, Fraction, Fraction, Fraction, list[tuple[int, int]]]:
    """Exact Fraction Box+Plank minimax slack via Dinic max-flow.

    Returns (slack, pool, m_F, g_F, worst_E) where:
      slack = min_{E <= F} (g(E) + pool - m(E))
    and p in P_univ^{asym}(A, w) iff slack >= 0.
    """
    e_asym, f_pairs, c_asym, u_asym, gamma_sym = asymdom_sets(adj)
    pool = sum((p[i] * w[k] for i, k in c_asym), ZERO) - sum((p[a] * w[b] for a, b in e_asym), ZERO)
    m_f = sum((p[a] * w[b] for a, b in f_pairs), ZERO)
    g_f = sum((p[i] * w[k] for i, k in u_asym if gamma_sym[(i, k)]), ZERO)

    # Max-flow: S -> F (cap p_a w_b), F -> U_asym (inf if e in Gamma_sym[u]), U_asym -> T (cap p_i w_k)
    nf = len(f_pairs)
    nu = len(u_asym)
    f_idx = {e: idx for idx, e in enumerate(f_pairs)}
    s_node = nf + nu
    t_node = nf + nu + 1
    dinic = ExactDinic(t_node + 1)
    inf_cap = m_f + sum((p[i] * w[k] for i, k in u_asym), ZERO) + ONE
    for idx, (a, b) in enumerate(f_pairs):
        cap = p[a] * w[b]
        if cap > ZERO:
            dinic.add_edge(s_node, idx, cap)
    for uidx, (i, k) in enumerate(u_asym):
        cap = p[i] * w[k]
        if cap > ZERO:
            dinic.add_edge(nf + uidx, t_node, cap)
        for e in gamma_sym[(i, k)]:
            dinic.add_edge(f_idx[e], nf + uidx, inf_cap)

    flow = dinic.max_flow(s_node, t_node, inf_cap)
    # By Max-Flow Min-Cut: flow = min_{E <= F} (m(F \ E) + g(E)) = m(F) + min_{E <= F} (g(E) - m(E))
    reach = dinic.reachable_from(s_node)
    worst_e = [f_pairs[idx] for idx in range(nf) if idx in reach]
    # Independently evaluate g(worst_e) - m(worst_e) directly to cross-check!
    e_set = set(worst_e)
    g_e = sum((p[i] * w[k] for i, k in u_asym if any(e in e_set for e in gamma_sym[(i, k)])), ZERO)
    m_e = sum((p[a] * w[b] for a, b in worst_e), ZERO)
    assert flow - m_f == g_e - m_e
    slack = flow - m_f + pool
    return slack, pool, m_f, g_f, worst_e


def verify_asymdom_hall_flow_cert(
    adj: list[list[int]],
    w: list[Fraction],
    p: list[Fraction],
    f_flow: dict[tuple[tuple[int, int], tuple[int, int]], Fraction],
    u_alloc: dict[tuple[int, int], Fraction],
) -> tuple[Fraction, Fraction]:
    """Directly verify an explicit closed-form AsymDomHallFlowCert (zero LP!).

    Checks:
      (Nonneg) p >= 0, sum(p) == 1, f >= 0, u >= 0, f supported on e in Gamma_sym[u]
      (S_sym)  forall u in U_asym: sum_e f(u, e) <= p_{u1} * w_{u2}
      (D_sym)  forall e in F: u(e) + sum_u f(u, e) == p_{e1} * w_{e2}
      (Pool)   sum_{E_asym} p_a w_b + sum_{F} u(e) <= sum_{C_asym} p_i w_k
    Returns (pool_lhs, pool_rhs) with pool_lhs <= pool_rhs.
    """
    e_asym, f_pairs, c_asym, u_asym, gamma_sym = asymdom_sets(adj)
    assert sum(p) == ONE and all(pi >= ZERO for pi in p)
    u_set = set(u_asym)
    f_set = set(f_pairs)
    out_sum: dict[tuple[int, int], Fraction] = {u: ZERO for u in u_asym}
    in_sum: dict[tuple[int, int], Fraction] = {e: ZERO for e in f_pairs}
    for (u_pair, e_pair), val in f_flow.items():
        assert val >= ZERO
        if val > ZERO:
            assert u_pair in u_set, f"{u_pair} not in U_asym"
            assert e_pair in f_set, f"{e_pair} not in F"
            assert e_pair in gamma_sym[u_pair], f"{e_pair} not in Gamma_sym[{u_pair}]"
            out_sum[u_pair] = out_sum[u_pair] + val
            in_sum[e_pair] = in_sum[e_pair] + val
    for i, k in u_asym:
        assert out_sum[(i, k)] <= p[i] * w[k], f"(S_sym) violated at {(i, k)}"
    for a, b in f_pairs:
        uv = u_alloc.get((a, b), ZERO)
        assert uv >= ZERO
        assert uv + in_sum[(a, b)] == p[a] * w[b], f"(D_sym) violated at {(a, b)}"
    pool_lhs = sum((p[a] * w[b] for a, b in e_asym), ZERO) + sum((u_alloc.get(e, ZERO) for e in f_pairs), ZERO)
    pool_rhs = sum((p[i] * w[k] for i, k in c_asym), ZERO)
    assert pool_lhs <= pool_rhs, f"(Pool) violated: {pool_lhs} > {pool_rhs}"
    return pool_lhs, pool_rhs


# ============================================================================
# Canonical Host Builders
# ============================================================================

def build_circulant(n: int, steps: list[int]) -> list[list[int]]:
    adj = [[0] * n for _ in range(n)]
    for i in range(n):
        for s in steps:
            adj[i][(i + s) % n] = 1
    return adj


def build_g6_bip() -> list[list[int]]:
    g = [[0] * 6 for _ in range(6)]
    for h in range(3):
        g[h][3 + h] = 1
        g[h][3 + (h + 1) % 3] = 1
        g[3 + (h + 2) % 3][h] = 1
    return g


def build_circ_bip(k: int) -> list[list[int]]:
    """Prime diameter-3 C_3-free bipartite tournament CircBip_{2k-1} (n = 4k - 2)."""
    m = 2 * k - 1
    n = 2 * m
    adj = [[0] * n for _ in range(n)]
    for i in range(m):
        for s in range(m):
            j = m + (i + s) % m
            if s < k:
                adj[i][j] = 1
            else:
                adj[j][i] = 1
    return adj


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


def build_mycielski_undir(edges: list[tuple[int, int]], n: int) -> tuple[int, list[tuple[int, int]]]:
    """Mycielski transformation M(G): preserves K_3-freeness and increases chi by +1."""
    new_n = 2 * n + 1
    w_node = 2 * n
    new_edges = list(edges)
    for u, v in edges:
        new_edges.append((u, n + v))
        new_edges.append((v, n + u))
    for i in range(n):
        new_edges.append((n + i, w_node))
    return new_n, new_edges


# ============================================================================
# SUITE 1A — Theorem 1.1 (`frac_kp_cover_coupled_half_qk` & `D_4^{chord}`)
# ============================================================================

def constructive_thm11_dual_qk(
    adj: list[list[int]],
    kp_cover: list[tuple[Fraction, set[int]]],
    kappa: Fraction,
    a_in: list[Fraction],
    b_in: list[Fraction],
) -> set[int]:
    """Exact 3-step constructive proof of Theorem 1.1."""
    n = len(adj)
    assert is_sink_free(adj)
    assert kappa <= HALF
    assert sum((p for p, _ in kp_cover), ZERO) == ONE
    for v in range(n):
        cov_v = sum((p for p, k_set in kp_cover if v in k_set), ZERO)
        assert cov_v >= kappa

    # Step 1: Support Disjointification
    a1 = [ZERO] * n
    b1 = [ZERO] * n
    for v in range(n):
        mv = a_in[v] if a_in[v] < b_in[v] else b_in[v]
        a1[v] = a_in[v] - mv
        b1[v] = b_in[v] - mv
        assert a1[v] == ZERO or b1[v] == ZERO

    # Step 2: Edge-Peeling making M = supp(a2) independent
    a2 = a1[:]
    while True:
        found = False
        for u in range(n):
            if a2[u] > ZERO:
                for v in range(n):
                    if a2[v] > ZERO and adj[u][v]:
                        delta = a2[u] if a2[u] < a2[v] else a2[v]
                        a2[u] = a2[u] - delta
                        a2[v] = a2[v] - delta
                        found = True
                        break
            if found:
                break
        if not found:
            break
    m_set = {v for v in range(n) if a2[v] > ZERO}
    assert is_indep(adj, m_set)

    # Step 3: Kernel-Perfect Target Lemma on T_K = K \ M + best K in supp(rho)
    target_rhs = kappa * sum(b_in, ZERO) - (ONE - kappa) * sum(a_in, ZERO)
    best_q: set[int] | None = None
    best_val: Fraction | None = None
    for _, k_set in kp_cover:
        t_k = k_set - m_set
        q_k = target_lemma_qk(adj, t_k)
        n_in_q = closed_in_nbrs(adj, q_k)
        lhs = sum((b_in[v] for v in n_in_q), ZERO) - sum((a_in[v] for v in q_k), ZERO)
        if best_val is None or lhs > best_val:
            best_val = lhs
            best_q = q_k
    assert best_q is not None and best_val is not None and best_val >= target_rhs
    return best_q


def suite_1a() -> None:
    rng = random.Random(10101)
    # 1A.1: Constructive 3-step dual proof across diverse KP covers (kappa = 1/2, 1/3, 3/7)
    test_cases: list[tuple[str, list[list[int]], list[tuple[Fraction, set[int]]], Fraction]] = []

    c5 = build_circulant(5, [1])
    test_cases.append(("C_5 (2-KP, kappa=1/2)", c5, [(HALF, {0, 1, 2}), (HALF, {3, 4})], HALF))

    t5 = build_circulant(5, [1, 2])
    test_cases.append(("T_5^reg (2-KP, kappa=1/2)", t5, [(HALF, {0, 1, 2}), (HALF, {3, 4})], HALF))

    # 4-colorable digraph with rich digons (each pair of color classes is bipartite -> KP!)
    d_4col = [[0] * 8 for _ in range(8)]
    parts = [{0, 1}, {2, 3}, {4, 5}, {6, 7}]
    for pi in range(4):
        for pj in range(4):
            if pi == pj:
                continue
            for u in parts[pi]:
                for v in parts[pj]:
                    if (u + v) % 2 == 0 or (pi + 1) % 4 == pj:
                        d_4col[u][v] = 1
    test_cases.append((
        "4-colorable w/ digons (2-KP, kappa=1/2)",
        d_4col,
        [(HALF, {0, 1, 2, 3}), (HALF, {4, 5, 6, 7})],
        HALF,
    ))

    # T_7^{Paley} with BOTH 3-KP (kappa=1/3) and cyclic fractional KP cover (kappa=3/7)
    t7 = build_circulant(7, [1, 2, 4])
    test_cases.append((
        "T_7^Paley (3-KP, kappa=1/3)",
        t7,
        [(THIRD, {0, 1, 2}), (THIRD, {3, 4, 5}), (THIRD, {6})],
        THIRD,
    ))
    test_cases.append((
        "T_7^Paley (frac KP, kappa=3/7)",
        t7,
        [(Fraction(1, 7), {i, (i + 1) % 7, (i + 2) % 7}) for i in range(7)],
        Fraction(3, 7),
    ))

    dual_checks = 0
    for name, adj, cover, kappa in test_cases:
        for _, ks in cover:
            assert is_kernel_perfect_on(adj, ks), f"{name}: cover part not KP"
        n = len(adj)
        for _ in range(15):
            a_w = [Fraction(rng.randint(0, 7), rng.randint(1, 5)) for _ in range(n)]
            b_w = [Fraction(rng.randint(0, 7), rng.randint(1, 5)) for _ in range(n)]
            constructive_thm11_dual_qk(adj, cover, kappa, a_w, b_w)
            dual_checks += 1

    # 1A.2: Exhaustive sink-free n = 3 HasCoupledHalfQK check via exact Fraction simplex
    sf3_count = 0
    for bits in range(1 << 6):
        arcs = []
        pairs = [(i, j) for i in range(3) for j in range(3) if i != j]
        for idx, (u, v) in enumerate(pairs):
            if (bits >> idx) & 1:
                arcs.append((u, v))
        adj = adj_from_arcs(3, arcs)
        if not is_sink_free(adj):
            continue
        sf3_count += 1
        qks = all_qks(adj)
        # Rows 0..n-1: 1[v not in Q]; rows n..2n-1: 1[v in N^-[Q]]
        mat = []
        for v in range(3):
            mat.append([ONE if v not in q else ZERO for q in qks])
        for v in range(3):
            mat.append([ONE if v in closed_in_nbrs(adj, set(q)) else ZERO for q in qks])
        val, _, _ = exact_zero_sum_game(mat)
        assert val >= HALF

    # 1A.3: Exact sharp n = 4 separation on D_4^{chord}
    d4 = adj_from_arcs(4, [(0, 2), (2, 1), (1, 3), (3, 0), (2, 3)])
    qks_d4 = sorted([tuple(sorted(q)) for q in all_qks(d4)])
    assert qks_d4 == [(0,), (0, 1), (3,)], f"Unexpected QKs on D_4^chord: {qks_d4}"
    q_sets = [set(q) for q in qks_d4]

    mat_coupled = (
        [[ONE if v not in q else ZERO for q in q_sets] for v in range(4)]
        + [[ONE if v in closed_in_nbrs(d4, q) else ZERO for q in q_sets] for v in range(4)]
    )
    val_coupled, _, _ = exact_zero_sum_game(mat_coupled)
    assert val_coupled == HALF

    mat_half = [[half_credit(d4, q, v) for q in q_sets] for v in range(4)]
    val_half, _, _ = exact_zero_sum_game(mat_half)
    assert val_half == HALF

    mat_joint = (
        [[ONE if v not in q else ZERO for q in q_sets] for v in range(4)]
        + [[half_credit(d4, q, v) for q in q_sets] for v in range(4)]
    )
    val_joint, _, y_joint = exact_zero_sum_game(mat_joint)
    assert val_joint == THIRD and val_joint < HALF
    assert y_joint[2] == THIRD and y_joint[0] + y_joint[1] == Fraction(2, 3)

    print(
        f"[Suite 1A PASS] Thm 1.1: {dual_checks} constructive 3-step dual checks passed; "
        f"all {sf3_count} sink-free n=3 pass HasCoupledHalfQK; "
        f"D_4^chord exact separation: coupled={val_coupled}, halfCov={val_half}, joint={val_joint} < 1/2"
    )


# ============================================================================
# SUITE 1B — Theorem 1.2 (Source-Peeling + Unified Nemhauser-Trotter Closure)
# ============================================================================

def verify_coupled_half_qk_dist(adj: list[list[int]], dist: list[tuple[Fraction, frozenset[int]]]) -> None:
    n = len(adj)
    assert sum((p for p, _ in dist), ZERO) == ONE
    for p, q in dist:
        assert p >= ZERO
        if p > ZERO:
            assert is_qk(adj, set(q)), f"Invalid QK {q} in distribution"
    for v in range(n):
        prob_in = sum((p for p, q in dist if v in q), ZERO)
        prob_cov = sum((p for p, q in dist if v in closed_in_nbrs(adj, set(q))), ZERO)
        assert prob_in <= HALF, f"v={v} has Pr[v in Q]={prob_in} > 1/2"
        assert prob_cov >= HALF, f"v={v} has Pr[v in N^-[Q]]={prob_cov} < 1/2"


def source_peel_lift(
    adj: list[list[int]],
    u: int,
    sub_dist: list[tuple[Fraction, frozenset[int]]],
) -> list[tuple[Fraction, frozenset[int]]]:
    """Exact 5-line Source-Peeling lift of Theorem 1.2(1)."""
    n = len(adj)
    assert all(not adj[v][u] for v in range(n)), "u must be a source"
    n_out_u = {v for v in range(n) if adj[u][v]}
    assert n_out_u, "D must be sink-free"

    e0: list[tuple[Fraction, frozenset[int]]] = []
    e1: list[tuple[Fraction, frozenset[int]]] = []
    e2: list[tuple[Fraction, frozenset[int]]] = []
    for prob, q in sub_dist:
        if prob == ZERO:
            continue
        q_set = set(q)
        if n_out_u & q_set:
            e0.append((prob, q))
        elif n_out_u & closed_in_nbrs(adj, q_set):
            e1.append((prob, q))
        else:
            e2.append((prob, q))

    p1 = sum((p for p, _ in e1), ZERO)
    p2 = sum((p for p, _ in e2), ZERO)
    assert p2 <= HALF
    if p1 > ZERO:
        cand = fdiv(HALF - p2, p1)
        alpha = ONE if cand > ONE else cand
    else:
        alpha = ZERO

    lifted: dict[frozenset[int], Fraction] = {}

    def add_mass(q_fs: frozenset[int], mass: Fraction) -> None:
        if mass > ZERO:
            lifted[q_fs] = lifted.get(q_fs, ZERO) + mass

    for prob, q in e0:
        add_mass(q, prob)
    for prob, q in e2:
        add_mass(q | frozenset([u]), prob)
    for prob, q in e1:
        add_mass(q | frozenset([u]), alpha * prob)
        add_mass(q, (ONE - alpha) * prob)

    res = [(m, q) for q, m in lifted.items()]
    verify_coupled_half_qk_dist(adj, res)
    return res


def nt_unified_qk(adj: list[list[int]], i_star: set[int], s_star: set[int], h_star: set[int]) -> set[int]:
    """Exact constructive algorithm of Theorem 1.2(2a): Q = Q_U U K_c U I_1."""
    n = len(adj)
    assert i_star | s_star | h_star == set(range(n))
    assert not (i_star & s_star) and not (i_star & h_star) and not (s_star & h_star)
    assert is_indep(adj, i_star)
    assert len(s_star) <= len(i_star)
    # Check S* = N_G(I*)
    undir_i = {v for v in range(n) if v not in i_star and any(adj[u][v] or adj[v][u] for u in i_star)}
    assert undir_i == s_star

    s_hit = {s for s in s_star if any(adj[s][u] for u in i_star)}
    s_clean = s_star - s_hit
    u_set = {h for h in h_star if not any(adj[h][s] for s in s_star)}
    q_u = chvatal_lovasz_qk(adj, u_set)
    assert 2 * len(q_u) <= len(h_star), "H* violates fractional PM bound"

    n_in_qu = closed_in_nbrs(adj, q_u)
    s_clean_rem = s_clean - n_in_qu
    k_c = find_1kernel(adj, s_clean_rem)
    assert k_c is not None, "D[S_clean] must be kernel-perfect"

    n_in_kc = closed_in_nbrs(adj, k_c)
    s_hit_rem = s_hit - n_in_qu - n_in_kc
    i_free = {u for u in i_star if not any(adj[u][c] for c in k_c)}

    # Minimal Private-Predecessor Trimming for I_1 <= I_free absorbing s_hit_rem
    i_1: set[int] = set()
    for s in sorted(s_hit_rem):
        if any(adj[s][u] for u in i_1):
            continue
        witness = [u for u in sorted(i_free) if adj[s][u]]
        assert witness, "Hypothesis I* cap N+(S*) cap N-(S_clean) = empty violated"
        i_1.add(witness[0])
    # Inclusion-minimal trim
    for u in sorted(list(i_1)):
        cand = i_1 - {u}
        if all(any(adj[s][x] for x in cand) for s in s_hit_rem):
            i_1 = cand

    assert len(i_1) <= len(s_hit_rem)
    q = q_u | k_c | i_1
    assert is_qk(adj, q)
    assert 2 * len(q) <= n
    return q


def suite_1b() -> None:
    # 1B.1: Source-Peeling on addSources(C_5, c) (S1 O6) & 3-layer pyramid over T_5^reg and D_4^chord
    c5 = build_circulant(5, [1])
    # Coupled half-QK distribution on C_5: uniform over all 5 cyclic shifts of {i, i+2}
    mu_c5 = [(Fraction(1, 5), frozenset([i, (i + 2) % 5])) for i in range(5)]
    verify_coupled_half_qk_dist(c5, mu_c5)
    for c_cnt in range(1, 6):
        n = 5 + c_cnt
        adj = [[0] * n for _ in range(n)]
        for i in range(5):
            for j in range(5):
                adj[i][j] = c5[i][j]
        for s_idx in range(c_cnt):
            src = 5 + s_idx
            adj[src][s_idx % 5] = 1
            adj[src][(s_idx + 1) % 5] = 1
        cur_mu = mu_c5
        for step in range(c_cnt):
            sub_n = 5 + step + 1
            sub_adj = [row[:sub_n] for row in adj[:sub_n]]
            cur_mu = source_peel_lift(sub_adj, 5 + step, cur_mu)
        # Also verify an explicit Q in supp(cur_mu) has 2|Q| <= n
        assert any(2 * len(q) <= n for _, q in cur_mu)

    # 3-layer acyclic source pyramid over D_4^{chord} (core 0..3, sources 4..9 with cross-layer arcs)
    d4 = adj_from_arcs(4, [(0, 2), (2, 1), (1, 3), (3, 0), (2, 3)])
    mu_d4 = [(HALF, frozenset([0, 1])), (HALF, frozenset([3]))]
    verify_coupled_half_qk_dist(d4, mu_d4)
    n_pyr = 10
    pyr_adj = [[0] * n_pyr for _ in range(n_pyr)]
    for i in range(4):
        for j in range(4):
            pyr_adj[i][j] = d4[i][j]
    extra_arcs = [
        (4, 0), (4, 1),
        (5, 2), (5, 3),
        (6, 4), (6, 2),
        (7, 4), (7, 5),
        (8, 6), (8, 5),
        (9, 7), (9, 8), (9, 0),
    ]
    for u, v in extra_arcs:
        pyr_adj[u][v] = 1
    cur_mu = mu_d4
    for u in range(4, 10):
        sub_adj = [row[: u + 1] for row in pyr_adj[: u + 1]]
        cur_mu = source_peel_lift(sub_adj, u, cur_mu)
    verify_coupled_half_qk_dist(pyr_adj, cur_mu)

    # 1B.2: Unified Nemhauser-Trotter across all 3 regimes
    # Regime (b): Zero-hypothesis S* <= N^-(I*) (n = 24: I*=0..11, S*=T_5^reg on 12..16, H*=T_7^Paley on 17..23)
    n_b = 24
    adj_b = [[0] * n_b for _ in range(n_b)]
    t5 = build_circulant(5, [1, 2])
    t7 = build_circulant(7, [1, 2, 4])
    for i in range(5):
        for j in range(5):
            adj_b[12 + i][12 + j] = t5[i][j]
    for i in range(7):
        for j in range(7):
            adj_b[17 + i][17 + j] = t7[i][j]
    # Every u in I* has u -> S*, every s in S* has s -> I* (arbitrary digons & arcs)
    for u in range(12):
        adj_b[u][12 + (u % 5)] = 1
        adj_b[u][12 + ((u + 1) % 5)] = 1
    for s in range(5):
        adj_b[12 + s][2 * s] = 1
        adj_b[12 + s][2 * s + 1] = 1
    # Rich arcs between H* and S* (both directions, creating digons!)
    for h in range(7):
        adj_b[17 + h][12 + (h % 5)] = 1
        adj_b[12 + (h % 5)][17 + h] = 1
    q_b = nt_unified_qk(adj_b, set(range(12)), set(range(12, 17)), set(range(17, 24)))

    # Regime (a): Mixed S_hit = T_5^reg (10..14), S_clean = C_4 (15..18), H* = T_5^reg (19..23), I* = 0..9
    n_a = 24
    adj_a = [[0] * n_a for _ in range(n_a)]
    c4 = build_circulant(4, [1])
    for i in range(5):
        for j in range(5):
            adj_a[10 + i][10 + j] = t5[i][j]
            adj_a[19 + i][19 + j] = t5[i][j]
    for i in range(4):
        for j in range(4):
            adj_a[15 + i][15 + j] = c4[i][j]
    # I_a = {0..4} hit by S_hit (no arcs to S_clean); I_b = {5..9} sources into S_clean & S_hit
    for idx in range(5):
        adj_a[10 + idx][idx] = 1
        adj_a[idx][10 + ((idx + 1) % 5)] = 1
    for idx in range(5, 10):
        adj_a[idx][15 + (idx % 4)] = 1
        adj_a[idx][10 + (idx % 5)] = 1
    # Arcs between S_hit, S_clean, and H*
    for idx in range(4):
        adj_a[15 + idx][10 + idx] = 1
        adj_a[19 + idx][15 + idx] = 1
    adj_a[19 + 4][10 + 4] = 1
    q_a = nt_unified_qk(adj_a, set(range(10)), set(range(10, 19)), set(range(19, 24)))

    # Regime (c): Pure source-deficiency d^-(I*) = 0, H* != empty (core S*=C_3, H*=C_5, 2-KP -> HasCoupledHalfQK)
    n_c = 14  # Core 0..7 (S*=0..2, H*=3..7), I*=8..13
    adj_c = [[0] * n_c for _ in range(n_c)]
    c3 = build_circulant(3, [1])
    for i in range(3):
        for j in range(3):
            adj_c[i][j] = c3[i][j]
    for i in range(5):
        for j in range(5):
            adj_c[3 + i][3 + j] = c5[i][j]
    # Arcs between S* and H* keeping D[0..7] 2-KP: K1={0,1,3,4,5}, K2={2,6,7}
    adj_c[3][0] = 1
    adj_c[4][1] = 1
    adj_c[2][6] = 1
    core_c = [row[:8] for row in adj_c[:8]]
    assert is_kernel_perfect_on(core_c, {0, 1, 3, 4, 5}) and is_kernel_perfect_on(core_c, {2, 6, 7})
    qks_core = all_qks(core_c)
    mat_core = (
        [[ONE if v not in q else ZERO for q in qks_core] for v in range(8)]
        + [[ONE if v in closed_in_nbrs(core_c, set(q)) else ZERO for q in qks_core] for v in range(8)]
    )
    val_c, _, y_c = exact_zero_sum_game(mat_core)
    assert val_c >= HALF
    cur_mu_c = [(y_c[idx], qks_core[idx]) for idx in range(len(qks_core)) if y_c[idx] > ZERO]
    for u in range(8, 14):
        adj_c[u][u % 3] = 1
        adj_c[u][(u + 1) % 3] = 1
        sub_adj = [row[: u + 1] for row in adj_c[: u + 1]]
        cur_mu_c = source_peel_lift(sub_adj, u, cur_mu_c)
    verify_coupled_half_qk_dist(adj_c, cur_mu_c)
    assert any(2 * len(q) <= n_c for _, q in cur_mu_c)

    print(
        f"[Suite 1B PASS] Thm 1.2: Source-Peeling passed on addSources(C_5, 1..5) & 3-layer D_4^chord pyramid; "
        f"NT Unified passed all 3 regimes (Regime b |Q|={len(q_b)}/24, Regime a |Q|={len(q_a)}/24, Regime c HasCoupledHalfQK on n=14)"
    )


# ============================================================================
# SUITE 1C — Theorem 1.3 (`noHaven3_vecChi_le_two_and_es_qk`)
# ============================================================================

def nohaven3_acyclic_2color(adj: list[list[int]], verts: set[int] | None = None) -> tuple[dict[int, int], int]:
    """Exact 12-line constructive proof of Theorem 1.3 (`not HasDirectedHaven D 3 => vec_chi <= 2`).

    Returns (coloring, subcase2b_hits) where coloring maps each v in verts to {0, 1}.
    """
    if verts is None:
        verts = set(range(len(adj)))
    v_list = sorted(verts)
    if len(v_list) <= 2:
        return {v: idx for idx, v in enumerate(v_list)}, 0

    comps = sccs_on(adj, verts)
    if len(comps) > 1:
        col: dict[int, int] = {}
        hits = 0
        for comp in comps:
            sub_col, sub_h = nohaven3_acyclic_2color(adj, set(comp))
            col.update(sub_col)
            hits += sub_h
        return col, hits

    # Strongly connected, |verts| >= 3: find minimum-size 1-guarded out-pocket (z, M)
    best_z = -1
    best_m: set[int] | None = None
    for z in v_list:
        rem = verts - {z}
        sub_sccs = sccs_on(adj, rem)
        if len(sub_sccs) <= 1:
            continue
        for comp in sub_sccs:
            m_cand = set(comp)
            if 1 <= len(m_cand) <= len(v_list) - 2:
                # Check 1-guarded: all arcs leaving m_cand go into m_cand U {z}
                if all(
                    (not adj[u][w]) or (w in m_cand) or (w == z)
                    for u in m_cand
                    for w in verts
                ):
                    if best_m is None or len(m_cand) < len(best_m):
                        best_m = m_cand
                        best_z = z
    assert best_m is not None and best_z != -1, "No 1-guarded out-pocket (graph has haven >= 3!)"

    z = best_z
    m_set = best_m
    a_set = verts - m_set

    if len(m_set) == 1:
        u = next(iter(m_set))
        col, hits = nohaven3_acyclic_2color(adj, a_set)
        col[u] = 1 - col[z]
        return col, hits

    e_out = {u for u in m_set if adj[u][z]}
    assert e_out
    if len(e_out) == 1:
        u0 = next(iter(e_out))
        col_a, ha = nohaven3_acyclic_2color(adj, a_set)
        col_m, hm = nohaven3_acyclic_2color(adj, m_set)
        if col_m[u0] == col_a[z]:
            col_m = {k: 1 - c for k, c in col_m.items()}
        col_a.update(col_m)
        return col_a, ha + hm

    # Subcase 2b: |E_out| >= 2 -> theorem proves E_in* = {w} (exact 2-portal cut (z, w)!)
    e_in = {y for y in m_set if any(adj[a][y] for a in a_set)}
    assert len(e_in) == 1, f"Expected unique portal w in E_in*, got {e_in}"
    w = next(iter(e_in))
    col_a, ha = nohaven3_acyclic_2color(adj, a_set)
    col_m, hm = nohaven3_acyclic_2color(adj, m_set)
    if col_m[w] == col_a[z]:
        col_m = {k: 1 - c for k, c in col_m.items()}
    col_a.update(col_m)
    return col_a, ha + hm + 1


def suite_1c() -> None:
    # 1C.1: Sharp boundary witness K_3^{bidir}
    k3b = adj_from_arcs(3, [(0, 1), (1, 0), (1, 2), (2, 1), (0, 2), (2, 0)])
    assert has_directed_haven_3(k3b)
    # Exhaustively verify no acyclic 2-coloring exists on K_3^{bidir}
    for mask in range(1 << 3):
        a0 = {i for i in range(3) if not ((mask >> i) & 1)}
        a1 = {i for i in range(3) if (mask >> i) & 1}
        assert not (is_acyclic_on(k3b, a0) and is_acyclic_on(k3b, a1))

    # 1C.2: Unbounded-clique dtw<=1 digon tower D_8 (U(D_8) = K_8, i->j for i<j, i+1->i)
    d8 = [[0] * 8 for _ in range(8)]
    for i in range(8):
        for j in range(i + 1, 8):
            d8[i][j] = 1
        if i + 1 < 8:
            d8[i + 1][i] = 1
    assert not has_directed_haven_3(d8)
    col_d8, _ = nohaven3_acyclic_2color(d8)
    a0_d8 = {v for v, c in col_d8.items() if c == 0}
    a1_d8 = {v for v, c in col_d8.items() if c == 1}
    assert is_acyclic_on(d8, a0_d8) and is_acyclic_on(d8, a1_d8)

    # 1C.3: Explicit 9-vertex not-Haven3 digon compound forcing >= 2 Subcase-2b 2-portal cuts!
    # Pocket M1 = {1,2,3} (C_3 + digon 1<->3), guard z1=0, portal w1=1, E_out={2,3} (|E_out|=2).
    # Pocket M2 = {5,6,7} (C_3 + digon 5<->7), guard z2=4, portal w2=5, E_out={6,7} (|E_out|=2).
    # Outer A = {0,4,8} with (0,4),(0,8),(4,8),(8,0),(8,5): every vertex has out-deg >= 2 even after peeling M1!
    arcs_2p = [
        # M1 = {1,2,3}
        (1, 2), (2, 3), (3, 1), (1, 3),
        (2, 0), (3, 0), (0, 1),
        # M2 = {5,6,7}
        (5, 6), (6, 7), (7, 5), (5, 7),
        (6, 4), (7, 4), (4, 5), (8, 5),
        # Outer {0, 4, 8}
        (0, 4), (0, 8), (4, 8), (8, 0),
    ]
    d_2p = adj_from_arcs(9, arcs_2p)
    assert not has_directed_haven_3(d_2p)
    col_2p, hits_2p = nohaven3_acyclic_2color(d_2p)
    assert hits_2p >= 2, f"Expected >= 2 Subcase-2b 2-portal cuts, got {hits_2p}"
    a0_2p = {v for v, c in col_2p.items() if c == 0}
    a1_2p = {v for v, c in col_2p.items() if c == 1}
    assert is_acyclic_on(d_2p, a0_2p) and is_acyclic_on(d_2p, a1_2p)

    # Verify Corollary: Thm 1.1 immediately yields HasCoupledHalfQK & 2*q_2 <= n on d_2p and d8!
    for adj_test, a0, a1 in [(d8, a0_d8, a1_d8), (d_2p, a0_2p, a1_2p)]:
        n = len(adj_test)
        assert is_sink_free(adj_test)
        # Dual check with a = 1, b = 0 -> guarantees Q with 2|Q| <= n
        q_small = constructive_thm11_dual_qk(
            adj_test, [(HALF, a0), (HALF, a1)], HALF, [ONE] * n, [ZERO] * n
        )
        assert 2 * len(q_small) <= n

    # 1C.4: 30 diverse randomly generated not-Haven3 digraphs with digons (n = 6..9)
    rng = random.Random(10303)
    tested_rand = 0
    total_2b = hits_2p
    while tested_rand < 30:
        n = rng.randint(6, 9)
        # Generate by starting from a base cycle + random extra arcs biased to create digons/pockets
        adj = [[0] * n for _ in range(n)]
        for i in range(n):
            adj[i][(i + 1) % n] = 1
        # Add random digons and short arcs
        extra = rng.randint(2, n + 2)
        for _ in range(extra):
            u = rng.randrange(n)
            v = rng.randrange(n)
            if u != v:
                adj[u][v] = 1
        if has_directed_haven_3(adj):
            continue
        tested_rand += 1
        col, h2b = nohaven3_acyclic_2color(adj)
        total_2b += h2b
        a0 = {v for v, c in col.items() if c == 0}
        a1 = {v for v, c in col.items() if c == 1}
        assert a0 | a1 == set(range(n)) and not (a0 & a1)
        assert is_acyclic_on(adj, a0) and is_acyclic_on(adj, a1)
        # Verify Thm 1.1 dual check for 2|Q| <= n
        q_r = constructive_thm11_dual_qk(adj, [(HALF, a0), (HALF, a1)], HALF, [ONE] * n, [ZERO] * n)
        assert 2 * len(q_r) <= n

    print(
        f"[Suite 1C PASS] Thm 1.3: K_3^bidir sharp witness verified (haven3=True, vec_chi=3); "
        f"12-line algorithm certified on D_8 (omega=8), 9v 2-portal compound, & {tested_rand} random not-Haven3 digon digraphs "
        f"(total Subcase-2b 2-portal hits={total_2b})"
    )


# ============================================================================
# SUITE 1D — Theorem 1.4 (All-r Bidirected-Clique `HasHalfCovGe(1/2)` & `D_6^{arc}`)
# ============================================================================

def bidirected_clique_kp_deletion_qks(adj: list[list[int]], c_set: set[int]) -> tuple[list[set[int]], int, int]:
    """Exact constructive algorithm of Theorem 1.4.

    Returns (family_of_QKs, |C_miss|, |I|). Certifies uniform half-credit >= 1/2 at EVERY vertex!
    """
    n = len(adj)
    # Verify C is a bidirected clique
    for x in c_set:
        for y in c_set:
            if x != y:
                assert adj[x][y] == 1, "C must be a bidirected clique"
    v0 = set(range(n)) - c_set
    q0 = find_1kernel(adj, v0)
    assert q0 is not None, "D[V0] must be kernel-perfect"
    n_in_q0 = closed_in_nbrs(adj, q0)
    c_miss = {x for x in c_set if x not in n_in_q0}
    if not c_miss:
        assert is_qk(adj, q0) and len(n_in_q0) == n
        return [q0], 0, 0

    q1: dict[int, set[int]] = {}
    q2: dict[int, set[int]] = {}
    a_sets: dict[int, set[int]] = {}
    for x in sorted(c_miss):
        n_x = {v for v in v0 if adj[v][x]}
        f_x = {v for v in v0 if adj[x][v] and not adj[v][x]}
        w_x = v0 - n_x - f_x
        q1_x = find_1kernel(adj, v0 - n_x)
        k_wx = find_1kernel(adj, w_x)
        assert q1_x is not None and k_wx is not None
        if not any(adj[x][q] for q in q1_x):
            k_full = q1_x | {x}
            assert is_qk(adj, k_full) and len(closed_in_nbrs(adj, k_full)) == n
            return [k_full], len(c_miss), 0
        q1[x] = q1_x
        q2[x] = k_wx | {x}
        a_sets[x] = f_x & q1_x

    # Choose inclusion-maximal I <= C_miss with pairwise disjoint A_x
    i_list: list[int] = []
    used_a: set[int] = set()
    for x in sorted(c_miss):
        if a_sets[x].isdisjoint(used_a):
            i_list.append(x)
            used_a |= a_sets[x]
    # Check inclusion-maximality
    for z in c_miss:
        if z not in i_list:
            assert any(not a_sets[z].isdisjoint(a_sets[x]) for x in i_list)

    fam = [q0] + [q1[x] for x in i_list] + [q2[x] for x in i_list]
    assert len(fam) == 2 * len(i_list) + 1
    for q in fam:
        assert is_qk(adj, q)
    # Exact pointwise uniform average check >= 1/2 at EVERY vertex
    denom = Fraction(len(fam), 1)
    for v in range(n):
        avg = fdiv(sum((half_credit(adj, q, v) for q in fam), ZERO), denom)
        assert avg >= HALF, f"Vertex {v} got avg half-credit {avg} < 1/2"
    return fam, len(c_miss), len(i_list)


def suite_1d() -> None:
    rng = random.Random(10404)
    tested_by_r: dict[int, int] = {}
    hard_overlap_hits = 0
    sink_hits = 0

    for r in range(1, 7):
        tested_by_r[r] = 0
        # Build 8 instances per r: V0 is bipartite (arbitrary digons inside V0 -> 100% KP by Richardson!)
        # or acyclic + digons; C = {0..r-1} is a bidirected clique K_r^{bidir}.
        for trial in range(8):
            m_v0 = 6 if r <= 3 else 8
            n = r + m_v0
            adj = [[0] * n for _ in range(n)]
            for x in range(r):
                for y in range(r):
                    if x != y:
                        adj[x][y] = 1
            # Make D[V0] bipartite on A_v0 = r..r+half-1, B_v0 = r+half..n-1 (hence KP even with digons!)
            mid = r + (m_v0 // 2)
            for u in range(r, mid):
                for v in range(mid, n):
                    if rng.randint(0, 2) != 0:
                        adj[u][v] = 1
                    if trial % 2 == 0 and rng.randint(0, 2) == 0:
                        adj[v][u] = 1
            # Add cross arcs between C and V0; on trials 0..2 force hard C_miss & overlapping A_x
            if trial < 3:
                # Connect C out to A_v0 (which won't be in Q0 if A_v0 -> B_v0) and B_v0 -> C selectively
                for u in range(r, mid):
                    adj[u][mid + ((u - r) % (n - mid))] = 1
                for x in range(r):
                    adj[x][r + (x % (mid - r))] = 1
                    adj[x][r + ((x + 1) % (mid - r))] = 1
                    adj[mid + (x % (n - mid))][x] = 1
                # Give one vertex in V0 a sink on trial == 2 to test arbitrary sinks!
                if trial == 2:
                    sink_v = n - 1
                    for j in range(n):
                        adj[sink_v][j] = 0
            else:
                for x in range(r):
                    for v in range(r, n):
                        if rng.randint(0, 3) == 0:
                            adj[x][v] = 1
                        if rng.randint(0, 3) == 0:
                            adj[v][x] = 1
            if not is_sink_free(adj):
                sink_hits += 1
            fam, cm, i_sz = bidirected_clique_kp_deletion_qks(adj, set(range(r)))
            tested_by_r[r] += 1
            if cm >= 2 and 1 <= i_sz < cm:
                hard_overlap_hits += 1

    # Explicit forced hard instance with r = 4, |C_miss| = 4, 1 <= |I| < 4 (shared A_x overlap!)
    # C = {0,1,2,3} (K_4^{bidir}), V0 = {4,5,6,7,8,9}:
    # Directed edges in V0: 4->5, 6->7, 8->9 -> unique Q0 = {5, 7, 9}
    # For x in {0,1,2}: x -> 4 (and 5 -> x, so N_x = {5} -> Q1_x = {4, 7, 9}, A_x = {4}!)
    # For x = 3: 3 -> 6, 7 -> 3 -> Q1_3 = {5, 6, 9}, A_3 = {6}!
    # Thus C_miss = {0,1,2,3}, A_0 = A_1 = A_2 = {4}, A_3 = {6} => |I| = 2 < 4 = |C_miss|!
    adj_hard = [[0] * 10 for _ in range(10)]
    for x in range(4):
        for y in range(4):
            if x != y:
                adj_hard[x][y] = 1
    for u, v in [(4, 5), (6, 7), (8, 9)]:
        adj_hard[u][v] = 1
    for x in [0, 1, 2]:
        adj_hard[x][4] = 1
        adj_hard[5][x] = 1
    adj_hard[3][6] = 1
    adj_hard[7][3] = 1
    fam_h, cm_h, i_h = bidirected_clique_kp_deletion_qks(adj_hard, {0, 1, 2, 3})
    assert cm_h == 4 and i_h == 2 and len(fam_h) == 5

    # 1D.2: Exact Sharp Directed-Arc tau_kp = 2 Separation on 6-vertex D_6^{arc}
    d6_arc = adj_from_arcs(
        6,
        [(0, 1), (0, 3), (1, 2), (1, 3), (2, 0), (2, 3), (3, 4), (4, 0), (4, 5), (5, 1), (5, 3)],
    )
    assert d6_arc[0][3] == 1 and d6_arc[3][0] == 0
    v0_6 = {1, 2, 4, 5}
    assert is_kernel_perfect_on(d6_arc, v0_6)
    na_in = {v for v in v0_6 if d6_arc[v][0]}
    na_out = {v for v in v0_6 if d6_arc[0][v]}
    nb_in = {v for v in v0_6 if d6_arc[v][3]}
    nb_out = {v for v in v0_6 if d6_arc[3][v]}

    # Collect EVERY valid 2-QK produced by ANY 1-kernel in the 9-template product-state grid {0,1,2}^2
    tmpl_qks_set: set[frozenset[int]] = set()
    for sa in (0, 1, 2):
        for sb in (0, 1, 2):
            if sa == 2 and sb == 2:
                continue  # 0 -> 3 forbids both in S
            s_part = ({0} if sa == 2 else set()) | ({3} if sb == 2 else set())
            excl: set[int] = set()
            if sa == 1:
                excl |= na_in
            elif sa == 2:
                excl |= na_in | na_out
            if sb == 1:
                excl |= nb_in
            elif sb == 2:
                excl |= nb_in | nb_out
            for k_fs in all_kernels_on(d6_arc, v0_6 - excl):
                q = s_part | set(k_fs)
                if is_qk(d6_arc, q):
                    tmpl_qks_set.add(frozenset(q))
    tmpl_qks = sorted(tmpl_qks_set, key=lambda q: sorted(q))
    mat_tmpl = [[half_credit(d6_arc, set(q), v) for q in tmpl_qks] for v in range(6)]
    val_tmpl, _, _ = exact_zero_sum_game(mat_tmpl)
    assert val_tmpl == Fraction(13, 27) and val_tmpl < HALF

    # Meanwhile full QK(D_6^{arc}) still satisfies HasHalfCovGe(1/2)!
    full_qks_6 = all_qks(d6_arc)
    mat_full_6 = [[half_credit(d6_arc, set(q), v) for q in full_qks_6] for v in range(6)]
    val_full_6, _, _ = exact_zero_sum_game(mat_full_6)
    assert val_full_6 >= HALF

    print(
        f"[Suite 1D PASS] Thm 1.4: All-r bidirected-clique KP-deletion certified for r=1..6 "
        f"(48+1 instances, sinks={sink_hits}, forced overlap |C_miss|=4 -> |I|=2, |F|=5); "
        f"D_6^arc sharp directed-arc separation: 9-template={val_tmpl} < 1/2 vs full QK={val_full_6} >= 1/2"
    )


# ============================================================================
# SUITE 2A — Theorem 2.1 (Saturated Collapse + Exact Polynomial Interval Refutations)
# ============================================================================

def certify_perron_poly_refutation(
    name: str,
    adj: list[list[int]],
    sx: list[int],
    sy: list[int],
    init_lo: Fraction,
    init_hi: Fraction,
    expected_poly_ints: list[int] | None,
    check_full_box_plank_E: list[tuple[int, int]] | None = None,
) -> tuple[list[int], Fraction, Fraction, Fraction]:
    """100% exact Fraction polynomial interval arithmetic certification of `(x, y)` refutation!

    Interpolates P(alpha) = det(K_alpha[sx, sy]) and adjugate cofactor vectors X(alpha), Y(alpha)
    over Q[alpha], bisects to a sharp exact rational bracket [lo, hi], and rigorously proves:
      1. P(lo) * P(hi) < 0 (exact root alpha* in (lo, hi))
      2. Active entries X_i(alpha) > 0 and Y_j(alpha) > 0 on the ENTIRE interval [lo, hi]
      3. Off-support rows (K_alpha Y)_i > 0 and off-support cols (X^T K_alpha)_j < 0 on [lo, hi]
         (so normalized (x*, y*) is an EXACT saddle optimal pair of K_{alpha*} with value 0!)
      4. Skew-circulation X(alpha)^T (D^T - D) Y(alpha) < 0 on the ENTIRE interval [lo, hi]
         (and if check_full_box_plank_E is given, g(E) + pool - m(E) < 0 on the ENTIRE interval!).
    """
    n = len(adj)
    m = len(sx)
    assert len(sy) == m

    def k_sub_at(a_val: Fraction) -> list[list[Fraction]]:
        return [
            [
                a_val * Fraction(adj[sx[i]][sy[j]], 1)
                + (ONE if sx[i] == sy[j] else ZERO)
                - ONE
                for j in range(m)
            ]
            for i in range(m)
        ]

    # Interpolate P(alpha) (degree <= m) at alpha = 0..m
    p_vals = [exact_det_frac(k_sub_at(Fraction(k, 1))) for k in range(m + 1)]
    p_poly = poly_interpolate_ints(p_vals)
    p_ints = [int(c) for c in p_poly]
    assert all(Fraction(c, 1) == orig for c, orig in zip(p_ints, p_poly))
    if expected_poly_ints is not None:
        assert p_ints == expected_poly_ints, f"{name}: poly {p_ints} != {expected_poly_ints}"

    # Bisect root bracket to width <= 2^{-22}
    lo, hi = bisect_poly_root(p_poly, init_lo, init_hi, 22)

    # Interpolate cofactor polynomials Y_j(alpha) (col r0=0 of adjugate) and X_i(alpha) (row c0=0)
    # Degree of each (m-1)x(m-1) minor is <= m - 1, so m interpolation points 0..m-1 suffice!
    y_polys_sub: list[list[Fraction]] = []
    for j in range(m):
        ys_j = []
        sign_j = ONE if (j % 2 == 0) else -ONE
        for k in range(m):
            mat = k_sub_at(Fraction(k, 1))
            minor = [[mat[r][c] for c in range(m) if c != j] for r in range(1, m)]
            ys_j.append(sign_j * exact_det_frac(minor))
        y_polys_sub.append(poly_interpolate_ints(ys_j))

    x_polys_sub: list[list[Fraction]] = []
    for i in range(m):
        xs_i = []
        sign_i = ONE if (i % 2 == 0) else -ONE
        for k in range(m):
            mat = k_sub_at(Fraction(k, 1))
            minor = [[mat[r][c] for c in range(1, m)] for r in range(m) if r != i]
            xs_i.append(sign_i * exact_det_frac(minor))
        x_polys_sub.append(poly_interpolate_ints(xs_i))

    # Orient signs so active entries are positive on [lo, hi]
    mid = (lo + hi) * HALF
    if poly_eval(y_polys_sub[0], mid) < ZERO:
        y_polys_sub = [poly_scale(yp, -ONE) for yp in y_polys_sub]
    if poly_eval(x_polys_sub[0], mid) < ZERO:
        x_polys_sub = [poly_scale(xp, -ONE) for xp in x_polys_sub]

    # Embed into full length-n polynomial vectors
    x_polys = [[ZERO] for _ in range(n)]
    y_polys = [[ZERO] for _ in range(n)]
    for idx, v in enumerate(sx):
        x_polys[v] = x_polys_sub[idx]
        blo, _ = poly_interval_bounds(x_polys[v], lo, hi)
        assert blo > ZERO, f"{name}: active X[{v}] not strictly positive on [{lo}, {hi}]"
    for idx, v in enumerate(sy):
        y_polys[v] = y_polys_sub[idx]
        blo, _ = poly_interval_bounds(y_polys[v], lo, hi)
        assert blo > ZERO, f"{name}: active Y[{v}] not strictly positive on [{lo}, {hi}]"

    # Algebraic adjugate sanity check: M(alpha) * Y(alpha) = P(alpha) * e_0 (exact polynomial identity!)
    sx_set = set(sx)
    sy_set = set(sy)
    poly_alpha = [ZERO, ONE]
    sum_y = [ZERO]
    for yp in y_polys:
        sum_y = poly_add(sum_y, yp)
    sum_x = [ZERO]
    for xp in x_polys:
        sum_x = poly_add(sum_x, xp)

    # Check off-support saddle inequalities strictly across [lo, hi]:
    #   (K_alpha Y)_i = alpha * sum_{j in N+(i)} Y_j + Y_i - sum_Y >= 0
    #   (X^T K_alpha)_j = alpha * sum_{i in N-(j)} X_i + X_j - sum_X <= 0
    for i in range(n):
        row_poly = poly_sub(y_polys[i], sum_y)
        out_sum_y = [ZERO]
        for j in range(n):
            if adj[i][j]:
                out_sum_y = poly_add(out_sum_y, y_polys[j])
        row_poly = poly_add(row_poly, poly_mul(poly_alpha, out_sum_y))
        if i in sx_set:
            # Exact algebraic identity in Q[alpha]: row_poly(alpha) = 0 mod P(alpha)
            assert poly_rem(row_poly, p_poly) == [ZERO], f"{name}: active row {i} not 0 mod P"
        else:
            if poly_rem(row_poly, p_poly) != [ZERO]:
                rlo, _ = poly_interval_bounds(row_poly, lo, hi)
                assert rlo > ZERO, f"{name}: off-support row {i} failed >= 0 on bracket"

    for j in range(n):
        col_poly = poly_sub(x_polys[j], sum_x)
        in_sum_x = [ZERO]
        for i in range(n):
            if adj[i][j]:
                in_sum_x = poly_add(in_sum_x, x_polys[i])
        col_poly = poly_add(col_poly, poly_mul(poly_alpha, in_sum_x))
        if j in sy_set:
            assert poly_rem(col_poly, p_poly) == [ZERO], f"{name}: active col {j} not 0 mod P"
        else:
            if poly_rem(col_poly, p_poly) != [ZERO]:
                _, chi = poly_interval_bounds(col_poly, lo, hi)
                assert chi < ZERO, f"{name}: off-support col {j} failed <= 0 on bracket"

    # Compute exact polynomial for unnormalized skew-circulation X(a)^T (D^T - D) Y(a)
    skew_poly = [ZERO]
    for u in range(n):
        for v in range(n):
            if adj[u][v]:
                # R_{xy} term: X[v] * Y[u]; D_{xy} term: X[u] * Y[v]
                skew_poly = poly_add(skew_poly, poly_mul(x_polys[v], y_polys[u]))
                skew_poly = poly_sub(skew_poly, poly_mul(x_polys[u], y_polys[v]))
    _, skew_hi = poly_interval_bounds(skew_poly, lo, hi)
    assert skew_hi < ZERO, f"{name}: skew circulation not strictly negative on bracket!"

    # Compute upper bound on normalized skew circulation (skew_hi / min((sum X)(sum Y)))
    norm_poly = poly_mul(sum_x, sum_y)
    norm_lo, _ = poly_interval_bounds(norm_poly, lo, hi)
    assert norm_lo > ZERO
    norm_skew_upper = fdiv(skew_hi, norm_lo)
    assert norm_skew_upper < ZERO

    # Optional exact Box+Plank slack polynomial at explicit E* <= F (for non-saturated N_7^{ns}!)
    if check_full_box_plank_E is not None:
        e_asym, _, c_asym, u_asym, gamma_sym = asymdom_sets(adj)
        e_set = set(check_full_box_plank_E)
        bp_poly = [ZERO]
        for i, k in u_asym:
            if any(e in e_set for e in gamma_sym[(i, k)]):
                bp_poly = poly_add(bp_poly, poly_mul(x_polys[i], y_polys[k]))
        for i, k in c_asym:
            bp_poly = poly_add(bp_poly, poly_mul(x_polys[i], y_polys[k]))
        for a, b in e_asym:
            bp_poly = poly_sub(bp_poly, poly_mul(x_polys[a], y_polys[b]))
        for a, b in check_full_box_plank_E:
            bp_poly = poly_sub(bp_poly, poly_mul(x_polys[a], y_polys[b]))
        _, bp_hi = poly_interval_bounds(bp_poly, lo, hi)
        assert bp_hi < ZERO, f"{name}: Box+Plank slack at E* not strictly negative!"

    return p_ints, lo, hi, norm_skew_upper


def suite_2a() -> None:
    rng = random.Random(20101)
    hosts = [
        ("C_4", build_circulant(4, [1])),
        ("G6_bip", build_g6_bip()),
        ("C_7(1,2)", build_circulant(7, [1, 2])),
        ("R_8", build_circulant(8, [1, 3])),
        ("H_2", build_handle_circle(2)),
        ("H_3", build_handle_circle(3)),
        ("N_3", build_circulant(11, [1, 2, 4])),
        ("C_10(1,2,3)", build_circulant(10, [1, 2, 3])),
        ("G8_marc", build_g8_marc()),
    ]
    id_checks = 0
    for name, adj in hosts:
        n = len(adj)
        assert is_saturated_c3_free(adj), f"{name} should be saturated C_3-free"
        dist = get_dists(adj)
        e_asym, f_pairs, c_asym, u_asym, _ = asymdom_sets(adj)
        # Verify exact saturated collapse: F = C_asym = S and U_asym = (A^o)^T
        s_pairs = sorted((i, j) for i in range(n) for j in range(n) if dist[i][j] == 2)
        rev_arcs = sorted((j, i) for i in range(n) for j in range(n) if adj[i][j])
        assert sorted(f_pairs) == sorted(c_asym) == s_pairs
        assert sorted(u_asym) == rev_arcs

        # Random rational weights w, p verifying ALL identities of Thm 2.1(1)-(4)
        for _ in range(3):
            w_raw = [Fraction(rng.randint(1, 9), rng.randint(1, 4)) for _ in range(n)]
            p_raw = [Fraction(rng.randint(1, 9), rng.randint(1, 4)) for _ in range(n)]
            w_tot = sum(w_raw, ZERO)
            p_tot = sum(p_raw, ZERO)
            w = [fdiv(v, w_tot) for v in w_raw]
            p = [fdiv(v, p_tot) for v in p_raw]

            # (1) Universal pool(A, w, w/W) - m(F) = -(1/W) w(U_asym)
            _, pool_ww, mf_ww, _, _ = exact_asymdom_slack(adj, w, w)
            w_uasym = sum((w[i] * w[k] for i, k in u_asym), ZERO)
            assert pool_ww - mf_ww == -w_uasym

            # (2) 2-Boundary identity M(i, empty) + M(i, F) = (K_3 w)_i
            k3_w = [w[i] + Fraction(3, 1) * sum((w[j] for j in range(n) if adj[i][j]), ZERO) - ONE for i in range(n)]
            for i in range(n):
                wnp = sum((w[j] for j in range(n) if adj[i][j]), ZERO)
                wnm = sum((w[j] for j in range(n) if adj[j][i]), ZERO)
                ws = sum((w[j] for j in range(n) if dist[i][j] == 2), ZERO)
                assert (wnp - wnm) + (wnp - ws) == k3_w[i]

            # (3) Self-dual pool(A, w, w) = -w^T K_3 w AND Boundary-Sum Theorem
            wt_k3_w = sum((w[i] * k3_w[i] for i in range(n)), ZERO)
            assert pool_ww == -wt_k3_w
            _, pool_pw, mf_pw, gf_pw, _ = exact_asymdom_slack(adj, w, p)
            b_empty_plus_pool = ZERO + pool_pw
            b_f_plus_pool = gf_pw - mf_pw + pool_pw
            pt_k3_w = sum((p[i] * k3_w[i] for i in range(n)), ZERO)
            assert b_empty_plus_pool + b_f_plus_pool <= -pt_k3_w

            # (4) Single-Vertex Bipartite Max-Flow iff on vertex v0 = 0
            v0 = 0
            e_v0 = [ONE if i == v0 else ZERO for i in range(n)]
            slack_v0, _, _, _, _ = exact_asymdom_slack(adj, w, e_v0)
            f_v0 = [b for b in range(n) if b != v0 and not adj[v0][b] and not adj[b][v0]]
            nin_v0 = [u for u in range(n) if adj[u][v0]]
            nout_v0 = [u for u in range(n) if adj[v0][u]]
            nf0 = len(f_v0)
            ni0 = len(nin_v0)
            s_id = nf0 + ni0
            t_id = nf0 + ni0 + 1
            dn = ExactDinic(t_id + 1)
            inf_c = ONE + ONE
            for fi, b in enumerate(f_v0):
                dn.add_edge(s_id, fi, w[b])
            for ui, u in enumerate(nin_v0):
                dn.add_edge(nf0 + ui, t_id, w[u])
            for fi, b in enumerate(f_v0):
                for ui, u in enumerate(nin_v0):
                    if adj[b][u]:
                        dn.add_edge(fi, nf0 + ui, inf_c)
            mf_v0 = dn.max_flow(s_id, t_id, inf_c)
            assert slack_v0 == mf_v0 - sum((w[u] for u in nout_v0), ZERO)
            id_checks += 1

    # (5) Exact Fraction Polynomial Interval Refutations of Bi-Eigenvector (x, y)!
    # Refutation A1: Saturated prime diam-3 H_2 (n = 9)
    h2 = build_handle_circle(2)
    p_h2, lo_h2, hi_h2, skew_h2 = certify_perron_poly_refutation(
        "H_2",
        h2,
        [0, 1, 3, 4, 5, 6, 7],
        [0, 1, 2, 3, 4, 5, 6],
        Fraction(30697, 10000),
        Fraction(30698, 10000),
        [-1, 4, -12, 32, -49, 34, -13, 2],
    )
    assert skew_h2 < Fraction(-15, 10000)

    # Refutation A2: Saturated prime diam-3 G8_marc (n = 8)
    g8 = build_g8_marc()
    p_g8, lo_g8, hi_g8, skew_g8 = certify_perron_poly_refutation(
        "G8_marc",
        g8,
        [0, 1, 2, 7],
        [0, 1, 2, 3],
        Fraction(32340, 10000),
        Fraction(32341, 10000),
        [-1, 2, -3, 4, -1],
    )
    assert skew_g8 < Fraction(-59, 1000)

    # Refutation B: Full-support NON-saturated C_3-free N_7^{ns} (n = 7, diam 5)
    n7_ns = adj_from_arcs(
        7,
        [(0, 1), (0, 4), (1, 2), (1, 5), (2, 3), (3, 4), (4, 1), (4, 5), (5, 6), (6, 0)],
    )
    assert is_c3_free(n7_ns) and not is_saturated_c3_free(n7_ns)
    _, f_n7, _, _, _ = asymdom_sets(n7_ns)
    p_n7, lo_n7, hi_n7, skew_n7 = certify_perron_poly_refutation(
        "N_7^{ns}",
        n7_ns,
        list(range(7)),
        list(range(7)),
        Fraction(439, 100),
        Fraction(440, 100),
        None,
        check_full_box_plank_E=f_n7,
    )
    assert skew_n7 < ZERO

    print(
        f"[Suite 2A PASS] Thm 2.1: {id_checks} exact saturated identities & Max-Flow iff checks passed; "
        f"Exact Q[a] interval refutations certified: "
        f"H_2 (deg 7, skew < -15/10000), G8_marc (deg 4, skew < -59/1000), "
        f"N_7^ns full-support (deg {len(p_n7)-1}, skew < 0 & Box+Plank < 0)"
    )


# ============================================================================
# SUITE 2B — Theorem 2.2 (Bipartite Real-Weighted CH(3) & K_3-Free Perfect-Square)
# ============================================================================

def verify_bipartite_ch3(adj: list[list[int]], v1: set[int], v2: set[int], w: list[Fraction]) -> int:
    n = len(adj)
    assert v1 | v2 == set(range(n)) and not (v1 & v2)
    assert is_indep(adj, v1) and is_indep(adj, v2)
    for i in range(n):
        for j in range(n):
            assert not (adj[i][j] and adj[j][i]), "Must be oriented"
    w_tot = sum(w, ZERO)
    for v in range(n):
        if w[v] + Fraction(3, 1) * sum((w[u] for u in range(n) if adj[v][u]), ZERO) <= w_tot:
            return v
    raise AssertionError("Bipartite CH(3) violated!")


def verify_k3_free_perfect_square_and_ch3(adj: list[list[int]], w: list[Fraction], expect_ch3: bool) -> None:
    n = len(adj)
    # Check K_3-free oriented
    for u in range(n):
        for v in range(n):
            if adj[u][v]:
                assert not adj[v][u]
                for z in range(n):
                    if (adj[u][z] or adj[z][u]) and (adj[v][z] or adj[z][v]):
                        raise AssertionError("Graph contains an undirected K_3")
    w_tot = sum(w, ZERO)
    d_ww = sum((w[u] * w[v] for u in range(n) for v in range(n) if adj[u][v]), ZERO)
    sq_sum = ZERO
    cross_sum = ZERO
    for v in range(n):
        dp = sum((w[u] for u in range(n) if adj[v][u]), ZERO)
        dm = sum((w[u] for u in range(n) if adj[u][v]), ZERO)
        sq_sum = sq_sum + w[v] * (dp + dm) * (dp + dm)
        cross_sum = cross_sum + w[v] * dp * dm
    assert sq_sum <= w_tot * d_ww
    assert Fraction(4, 1) * cross_sum <= w_tot * d_ww
    if expect_ch3:
        assert any(
            w[v] + Fraction(3, 1) * sum((w[u] for u in range(n) if adj[v][u]), ZERO) <= w_tot
            for v in range(n)
        )


def suite_2b() -> None:
    rng = random.Random(20202)
    # 2B.1: Bipartite Oriented Real-Weighted CH(3)
    # Sharpness check on C_4 with w === 1 (every vertex achieves exact equality 1 + 3*1 == 4)
    c4 = build_circulant(4, [1])
    for v in range(4):
        assert 1 + 3 * sum(c4[v]) == 4
    verify_bipartite_ch3(c4, {0, 2}, {1, 3}, [ONE] * 4)

    bip_checks = 1
    for name, adj, v1, v2 in [
        ("G6_bip", build_g6_bip(), {0, 1, 2}, {3, 4, 5}),
        ("CircBip_5", build_circ_bip(3), set(range(5)), set(range(5, 10))),
        ("CircBip_7", build_circ_bip(4), set(range(7)), set(range(7, 14))),
    ]:
        n = len(adj)
        for _ in range(10):
            w = [Fraction(rng.randint(0, 100), rng.randint(1, 7)) for _ in range(n)]
            if sum(w, ZERO) == ZERO:
                w[0] = ONE
            verify_bipartite_ch3(adj, v1, v2, w)
            bip_checks += 1

    # 50 random sparse/dense skewed bipartite oriented digraphs
    for _ in range(50):
        n1 = rng.randint(2, 6)
        n2 = rng.randint(2, 6)
        n = n1 + n2
        adj = [[0] * n for _ in range(n)]
        for i in range(n1):
            for j in range(n1, n):
                mode = rng.randint(0, 2)
                if mode == 1:
                    adj[i][j] = 1
                elif mode == 2:
                    adj[j][i] = 1
        w = [Fraction(rng.randint(1, 50) ** 2, rng.randint(1, 5)) for _ in range(n)]
        verify_bipartite_ch3(adj, set(range(n1)), set(range(n1, n)), w)
        bip_checks += 1

    # 2B.2: K_3-Free Perfect-Square Mantel Identity & CH(3) on high-chi K_3-free digraphs!
    # C_5 (chi=3) -> Grotzsch M_4 (11v, chi=4) -> Mycielski M_5 (23v, chi=5)
    e_c5 = [(i, (i + 1) % 5) for i in range(5)]
    n_grotzsch, e_grotzsch = build_mycielski_undir(e_c5, 5)
    assert n_grotzsch == 11
    n_m5, e_m5 = build_mycielski_undir(e_grotzsch, n_grotzsch)
    assert n_m5 == 23

    def orient_random(n_v: int, edges: list[tuple[int, int]]) -> list[list[int]]:
        adj = [[0] * n_v for _ in range(n_v)]
        for u, v in edges:
            if rng.randint(0, 1) == 0:
                adj[u][v] = 1
            else:
                adj[v][u] = 1
        return adj

    k3_checks = 0
    for adj_k3 in [
        build_circulant(5, [1]),
        build_circulant(8, [1, 3]),  # R_8
        orient_random(n_grotzsch, e_grotzsch),
        orient_random(n_m5, e_m5),
        orient_random(n_grotzsch, e_grotzsch),
    ]:
        n = len(adj_k3)
        # Unweighted w === 1
        verify_k3_free_perfect_square_and_ch3(adj_k3, [ONE] * n, expect_ch3=True)
        k3_checks += 1
        # Balanced random weights with max w_v <= W / 4
        for _ in range(5):
            w = [Fraction(rng.randint(10, 20), rng.randint(1, 3)) for _ in range(n)]
            if max(w) * Fraction(4, 1) <= sum(w, ZERO):
                verify_k3_free_perfect_square_and_ch3(adj_k3, w, expect_ch3=True)
                k3_checks += 1
        # Arbitrary skewed weights still satisfy the Perfect-Square Mantel inequality!
        w_skew = [Fraction(rng.randint(1, 100), 1) for _ in range(n)]
        verify_k3_free_perfect_square_and_ch3(adj_k3, w_skew, expect_ch3=False)
        k3_checks += 1

    print(
        f"[Suite 2B PASS] Thm 2.2: {bip_checks} bipartite real-weighted CH(3) checks passed (sharp on C_4); "
        f"{k3_checks} K_3-free Perfect-Square Mantel & CH(3) checks passed (C_5, R_8, Grotzsch 11v chi=4, Mycielski M_5 23v chi=5)"
    )


# ============================================================================
# SUITE 2C — Theorem 2.3 (Bipartite Semicomplete Arc-Cancel & `CircBip_{2k-1}`)
# ============================================================================

def build_circbip_cert_le2(k: int, r: Fraction) -> tuple[list[list[int]], list[Fraction], list[Fraction]]:
    """Explicit zero-LP AsymDomHallFlowCert for CircBip_{2k-1} at 0 < r <= 2 (p = e_m)."""
    assert ZERO < r <= TWO
    m = 2 * k - 1
    n = 2 * m
    adj = build_circ_bip(k)
    w_raw = [r] * m + [ONE] * m
    w_tot = sum(w_raw, ZERO)
    w = [fdiv(v, w_tot) for v in w_raw]
    p = [ONE if i == m else ZERO for i in range(n)]

    # Explicit 2-to-1 disjoint matching of size 2*(k-1) from C_2(m) to N^-(m) with flow (r/2)/W each!
    half_r_norm = fdiv(r * HALF, w_tot)
    f_flow: dict[tuple[tuple[int, int], tuple[int, int]], Fraction] = {}
    # Matching 1: m + t -> k - 1 + t for t = 1..k-1
    for t in range(1, k):
        b_node = m + t
        i_node = k - 1 + t
        assert adj[b_node][i_node] == 1 and adj[i_node][m] == 1
        f_flow[((m, i_node), (m, b_node))] = half_r_norm
    # Matching 2: m + (k - 1 + t) -> k + t for t = 1..k-2; m + (2k - 2) -> 0
    for t in range(1, k - 1):
        b_node = m + k - 1 + t
        i_node = k + t
        assert adj[b_node][i_node] == 1 and adj[i_node][m] == 1
        f_flow[((m, i_node), (m, b_node))] = half_r_norm
    b_last = m + 2 * k - 2
    assert adj[b_last][0] == 1 and adj[0][m] == 1
    f_flow[((m, 0), (m, b_last))] = half_r_norm

    # Set u(e) = p_{e1} w_{e2} - in_sum(e) on all F
    _, f_pairs, _, _, _ = asymdom_sets(adj)
    in_sum: dict[tuple[int, int], Fraction] = {e: ZERO for e in f_pairs}
    for (_, e_pair), val in f_flow.items():
        in_sum[e_pair] = in_sum[e_pair] + val
    u_alloc = {e: p[e[0]] * w[e[1]] - in_sum[e] for e in f_pairs}
    lhs, rhs = verify_asymdom_hall_flow_cert(adj, w, p, f_flow, u_alloc)
    assert lhs == rhs
    # Verify exact spare capacity (2 - r) / (2 * W) on every vertex of C_2(m)
    expected_spare = fdiv(TWO - r, TWO * w_tot)
    for j in range(1, m):
        assert u_alloc[(m, m + j)] == expected_spare
    # Cross-check exact Box+Plank slack == min(r, (2 - r) * (k - 1)) / W
    sl_val, _, _, _, _ = exact_asymdom_slack(adj, w, p)
    cand_a = r
    cand_b = (TWO - r) * Fraction(k - 1, 1)
    expected_slack = fdiv(cand_a if cand_a < cand_b else cand_b, w_tot)
    assert sl_val == expected_slack
    return adj, w, p


def build_circbip_cert_ge2(k: int, r: Fraction) -> tuple[list[list[int]], list[Fraction], list[Fraction]]:
    """Explicit zero-LP AsymDomHallFlowCert for CircBip_{2k-1} at r >= 2 (p = (1/2)e_0 + (1/2)e_{2m-1})."""
    assert r >= TWO
    m = 2 * k - 1
    n = 2 * m
    adj = build_circ_bip(k)
    w_raw = [r] * m + [ONE] * m
    w_tot = sum(w_raw, ZERO)
    w = [fdiv(v, w_tot) for v in w_raw]
    a_node = 0
    b_node = 2 * m - 1
    assert adj[b_node][a_node] == 1 and adj[a_node][b_node] == 0
    p = [HALF if i in (a_node, b_node) else ZERO for i in range(n)]

    f_flow: dict[tuple[tuple[int, int], tuple[int, int]], Fraction] = {}
    # Type-1 arc cancellation for a' in N^-(b_node) = {k-1, ..., 2k-2}: flow (1/2) w_{a'} on ((b, a'), (a, a'))
    for ap in range(k - 1, 2 * k - 1):
        assert adj[ap][b_node] == 1
        f_flow[((b_node, ap), (a_node, ap))] = HALF * w[ap]
    # Type-2 disjoint matching for t = 1..k-2: t -> m + (k - 1 + t) in N^-(0), flow (1/2) * (1/W)
    one_half_norm = fdiv(HALF, w_tot)
    for t in range(1, k - 1):
        bp = m + k - 1 + t
        assert adj[t][bp] == 1 and adj[bp][a_node] == 1
        f_flow[((a_node, bp), (a_node, t))] = one_half_norm

    _, f_pairs, _, _, _ = asymdom_sets(adj)
    in_sum: dict[tuple[int, int], Fraction] = {e: ZERO for e in f_pairs}
    for (_, e_pair), val in f_flow.items():
        in_sum[e_pair] = in_sum[e_pair] + val
    u_alloc = {e: p[e[0]] * w[e[1]] - in_sum[e] for e in f_pairs}
    lhs, rhs = verify_asymdom_hall_flow_cert(adj, w, p, f_flow, u_alloc)
    expected_margin = fdiv(r - TWO, TWO * w_tot)
    assert rhs - lhs == expected_margin
    return adj, w, p


def suite_2c() -> None:
    # 2C.1: Unconditional All-k, All-r closure of CircBip_{2k-1} + sharp crossover at r = 2
    r_grid = [
        Fraction(1, 2), ONE, Fraction(3, 2), TWO,
        Fraction(5, 2), Fraction(3, 1), Fraction(5, 1), Fraction(10, 1),
    ]
    circ_certs = 0
    for k in (2, 3, 4, 5):
        for r in r_grid:
            if r <= TWO:
                build_circbip_cert_le2(k, r)
                circ_certs += 1
            if r >= TWO:
                adj, w, _ = build_circbip_cert_ge2(k, r)
                circ_certs += 1
                # At r > 2, verify NO single vertex e_v lies in P_univ^{asym} (sharp crossover at r = 2!)
                if r > TWO and k in (2, 3):
                    n = len(adj)
                    for v_test in (0, 2 * k - 1):  # By circulant symmetry, represents V1 and V2
                        ev = [ONE if i == v_test else ZERO for i in range(n)]
                        sl, _, _, _, _ = exact_asymdom_slack(adj, w, ev)
                        assert sl < ZERO, f"Expected single-vertex fail at k={k}, r={r}, v={v_test}"

    # 2C.2: Theorem 2.3(1) on 30 random bipartite semicomplete digraphs WITH digons (genuine diam 3)
    rng = random.Random(20303)
    semicomp_certs = 0
    for trial in range(30):
        n1 = rng.randint(3, 5)
        n2 = rng.randint(3, 5)
        n = n1 + n2
        adj = [[0] * n for _ in range(n)]
        for i in range(n1):
            for j in range(n1, n):
                mode = rng.randint(0, 4)
                if mode in (0, 1):
                    adj[i][j] = 1
                elif mode in (2, 3):
                    adj[j][i] = 1
                else:
                    adj[i][j] = 1
                    adj[j][i] = 1  # digon!
        w_raw = [Fraction(rng.randint(1, 8), 1) for _ in range(n)]
        w_tot = sum(w_raw, ZERO)
        w = [fdiv(v, w_tot) for v in w_raw]
        e_asym, f_pairs, c_asym, u_asym_l, _ = asymdom_sets(adj)
        c_set = set(c_asym)
        u_set_l = set(u_asym_l)
        f_set_l = set(f_pairs)
        v1_list = list(range(n1))
        v2_list = list(range(n1, n))

        # Try both symmetric orientations of Theorem 2.3(1): (a in V1, b in V2) and (a in V2, b in V1)
        found_cert = False
        for part_a, part_b in ((v1_list, v2_list), (v2_list, v1_list)):
            for a in part_a:
                for b in part_b:
                    if not (adj[b][a] and not adj[a][b]):
                        continue
                    c1_a = [ap for ap in part_a if ap != a and (a, ap) in c_set]
                    nin_b = {ap for ap in part_a if adj[ap][b] and not adj[b][ap]}
                    nin_a = [bp for bp in part_b if adj[bp][a] and not adj[a][bp]]
                    nout_a = [bp for bp in part_b if adj[a][bp] and not adj[bp][a]]
                    nout_b = [ap for ap in part_a if adj[b][ap] and not adj[ap][b]]
                    c1_hit = [ap for ap in c1_a if ap in nin_b]
                    left = [ap for ap in c1_a if ap not in nin_b]
                    nl = len(left)
                    nr = len(nin_a)
                    s_id = nl + nr
                    t_id = nl + nr + 1
                    dn = ExactDinic(t_id + 1)
                    inf_c = ONE + ONE
                    for li, ap in enumerate(left):
                        dn.add_edge(s_id, li, w[ap])
                    for ri, bp in enumerate(nin_a):
                        dn.add_edge(nl + ri, t_id, w[bp])
                    edge_handles: list[tuple[int, int, int, int]] = []
                    for li, ap in enumerate(left):
                        for ri, bp in enumerate(nin_a):
                            if adj[ap][bp]:
                                eu, ei = dn.add_edge(li, nl + ri, inf_c)
                                edge_handles.append((ap, bp, eu, ei))
                    mf = dn.max_flow(s_id, t_id, inf_c)
                    lhs_val = sum((w[ap] for ap in c1_hit), ZERO) + mf
                    rhs_val = sum((w[bp] for bp in nout_a), ZERO) + sum((w[ap] for ap in nout_b), ZERO)
                    if lhs_val >= rhs_val:
                        # Build explicit closed-form AsymDomHallFlowCert from Theorem 2.3(1) and verify!
                        p = [HALF if i in (a, b) else ZERO for i in range(n)]
                        f_flow: dict[tuple[tuple[int, int], tuple[int, int]], Fraction] = {}
                        for ap in c1_hit:
                            if (b, ap) in u_set_l:
                                f_flow[((b, ap), (a, ap))] = HALF * w[ap]
                        for ap, bp, eu, ei in edge_handles:
                            fl = dn.edge_flow(eu, ei)
                            if fl > ZERO and (a, bp) in u_set_l:
                                f_flow[((a, bp), (a, ap))] = HALF * fl
                        # Self-route any U_asym cap F pairs starting at a or b
                        for e in u_asym_l:
                            if e in f_set_l and p[e[0]] > ZERO:
                                f_flow[(e, e)] = p[e[0]] * w[e[1]]
                        in_sum: dict[tuple[int, int], Fraction] = {e: ZERO for e in f_pairs}
                        for (_, e_pair), val in f_flow.items():
                            in_sum[e_pair] = in_sum[e_pair] + val
                        u_alloc = {e: p[e[0]] * w[e[1]] - in_sum[e] for e in f_pairs}
                        verify_asymdom_hall_flow_cert(adj, w, p, f_flow, u_alloc)
                        semicomp_certs += 1
                        found_cert = True
                        break
                if found_cert:
                    break
            if found_cert:
                break

    assert semicomp_certs >= 20
    print(
        f"[Suite 2C PASS] Thm 2.3: {circ_certs} explicit zero-LP CircBip_{{2k-1}} certs verified "
        f"(k=2..5, r in [1/2..10], exact sharp crossover at r=2); "
        f"{semicomp_certs}/30 bipartite semicomplete digon arc-cancellation certs verified"
    )


# ============================================================================
# SUITE 2D — Theorem 2.4 (`U_asym <= F` Arbitrary-Diameter 3/4/5 Upgrade)
# ============================================================================

def verify_thm24_u_asym_subset_f(name: str, adj: list[list[int]], w_raw: list[Fraction]) -> int:
    n = len(adj)
    dist = get_dists(adj)
    diam = max(dist[i][j] for i in range(n) for j in range(n))
    e_asym, f_pairs, c_asym, u_asym, _ = asymdom_sets(adj)
    f_set = set(f_pairs)
    assert u_asym, f"{name}: expected U_asym != empty"
    assert all(e in f_set for e in u_asym), f"{name}: expected U_asym <= F"

    w_tot = sum(w_raw, ZERO)
    w = [fdiv(v, w_tot) for v in w_raw]
    # Part (1): Closed-form Weak-SD (p = w/W) with exact pool equality!
    p = w[:]
    f_flow = {(e, e): p[e[0]] * w[e[1]] for e in u_asym}
    c_set = set(c_asym)
    u_alloc = {e: (p[e[0]] * w[e[1]] if e in c_set else ZERO) for e in f_pairs}
    lhs, rhs = verify_asymdom_hall_flow_cert(adj, w, p, f_flow, u_alloc)
    assert lhs == rhs, f"{name}: expected exact pool equality"

    # Part (2): Single vertex i* with w(N^+_asym(i*)) <= w(N^-_asym(i*)) certifies AsymDomUnivCFZ!
    i_star = -1
    for i in range(n):
        wnp = sum((w[j] for j in range(n) if adj[i][j] and not adj[j][i]), ZERO)
        wnm = sum((w[j] for j in range(n) if adj[j][i] and not adj[i][j]), ZERO)
        if wnp <= wnm:
            i_star = i
            break
    assert i_star != -1
    p_single = [ONE if i == i_star else ZERO for i in range(n)]
    sl_single, _, _, _, _ = exact_asymdom_slack(adj, w, p_single)
    assert sl_single >= ZERO
    return diam


def build_c3_chain(num_triangles: int) -> list[list[int]]:
    """Chain of `num_triangles` directed C_3's glued at shared vertices (diam >= num_triangles)."""
    # Triangles: (0,1,2), (2,3,4), (4,5,6), ..., (2t-2, 2t-1, 2t)
    # Every arc lies in a C_3 -> its reverse is 2-covered (in C_asym) -> U_asym <= F!
    # Yet distance from 0 to 2t is >= num_triangles (arbitrary diameter 3, 4, 5, ...)!
    n = 2 * num_triangles + 1
    arcs: list[tuple[int, int]] = []
    for t in range(num_triangles):
        a, b, c = 2 * t, 2 * t + 1, 2 * t + 2
        arcs.extend([(a, b), (b, c), (c, a)])
    return adj_from_arcs(n, arcs)


def suite_2d() -> None:
    rng = random.Random(20404)
    # 1. Exact oriented (zero-digon) diameter-3 graph with U_asym != empty and U_asym <= F:
    #    Three C_3's: (0->1->2->0), (2->3->4->2), (0->1->4->0) -> every arc in C_3, dist(3,1) = 3 = diam!
    adj_d3_orient = adj_from_arcs(5, [(0, 1), (1, 2), (2, 0), (2, 3), (3, 4), (4, 2), (1, 4), (4, 0)])
    # 2. Exact digon-enriched diameter-3 graph with U_asym != empty and U_asym <= F:
    #    C3_chain(2) plus digon (1 <-> 3) -> diam = 3!
    adj_d3_digon = build_c3_chain(2)
    adj_d3_digon[1][3] = 1
    adj_d3_digon[3][1] = 1
    w5 = [Fraction(7, 1), ONE, Fraction(5, 1), Fraction(2, 1), Fraction(9, 1)]
    d3_ori = verify_thm24_u_asym_subset_f("orient_diam3", adj_d3_orient, w5)
    d3_dig = verify_thm24_u_asym_subset_f("digon_diam3", adj_d3_digon, w5)
    assert d3_ori == 3 and d3_dig == 3

    # 3. Arbitrary higher diameters (4, 6, 8) via C_3 chains with arbitrary skewed rational weights
    diams: list[int] = []
    for t in (2, 3, 4):
        adj = build_c3_chain(t)
        n = len(adj)
        d = 0
        for _ in range(3):
            w = [Fraction(rng.randint(1, 25), rng.randint(1, 5)) for _ in range(n)]
            d = verify_thm24_u_asym_subset_f(f"C3_chain_{t}", adj, w)
        diams.append(d)
    assert all(d >= 4 for d in diams)

    print(
        f"[Suite 2D PASS] Thm 2.4: U_asym <= F closed-form Weak-SD (exact pool equality) & single-vertex certs "
        f"verified across diameters {[d3_ori, d3_dig] + diams} (all U_asym != empty)"
    )


def main() -> int:
    t0 = time.monotonic_ns()
    suite_1a()
    suite_1b()
    suite_1c()
    suite_1d()
    suite_2a()
    suite_2b()
    suite_2c()
    suite_2d()
    elapsed_ms = (time.monotonic_ns() - t0) // 1000000
    print(f"ALL 8 SUITES PASSED IN 100% EXACT FRACTION ARITHMETIC ({elapsed_ms} ms).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
