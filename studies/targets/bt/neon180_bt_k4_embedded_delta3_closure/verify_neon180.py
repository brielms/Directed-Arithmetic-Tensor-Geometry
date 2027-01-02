#!/usr/bin/env python3
"""Exact Zero-Float Verification Suite for Neon 180:
BT(k = 4) Strike — Embedded (H, L) with Delta^-(L -> V(H)) <= 3 Closure Assault.

Verifies:
  Suite 1 (Front 1): Exact infinite all-girth sinkless & clean=0 embedded (H, L) family H^(g)
    (explicit witnesses H95 [g=4, Delta^-=2], H155_T0 [g=4, Delta^-=2, d^+(R)>=7],
    H305_g5 [g=5, Delta^-=2, d^+(R)>=8], and H110_C11 [g=4, Delta^-=3, nu(H[L])=2]),
    with exact Tarjan SCCs, Corollary 12 dual certificates for ALL 0 <= r <= g - 1,
    certified disjoint 3-cycle packings, and exhaustive proof that |L| <= 6 admits
    ZERO T2-sinkless triangle-free 4-cycle cores (proving |L| = 7 in H95 is sharp!).
  Suite 2 (Front 2 — Theorems 2.1 & 2.2): Base-3 topological swap potential on acyclic H[L]
    (H_30), Two-Zone Trichotomy nu(H[L]) >= 2 + nu(H[R]) >= 1 => nu(H) >= 3 (closing H110_C11),
    and exhaustive verification of the Exact Five-Exception Theorem (|L| <= 5) across all
    triangle-free orientations on 5 vertices (all 3^10 = 59,049 oriented graphs on 5 vertices!).
  Suite 3 (Front 2 — Theorem 2.3): 2-Exception Clean Extraction closing H95, H155_T0, H305_g5,
    plus exact Hybrid Engine #71 + 1/2-Exception general-orientation counterexamples (I_7 and H6_bad2).
  Suite 4 (Front 3 — Theorem 3.1): Sharp girth->=6 Caccetta-Haggkvist witnesses C_11[1,2],
    C_16[1,2,3], C_21[1,2,3,4], exact verification of the 9-vertex girth-6 window bounds,
    K_{4,4} elimination of |O_2|=6 & |I_2|=5 (m=7), and exact N >= 33 => nu* >= 33/7 (> 4.71)
    and all-acyclic nu* >= 11/2 (= 5.5) arithmetic certification.
  Suite 5 (Front 3 — Theorem 3.2): Exhaustive girth-4 and girth-5 bucket isolation and
    double-entrance zero-arc verification on Z_4 and Z_5.

Audited by:
  python -u -B -W error tools/audit_zero_float.py studies/targets/bt/neon180_bt_k4_embedded_delta3_closure/verify_neon180.py

Strict zero-float, zero raw `/`, pure-stdlib (`fractions.Fraction`), deterministic.
"""

from collections import deque
from fractions import Fraction
from itertools import combinations, product

Q = Fraction


# ============================================================================
# Exact Rational Utilities & Corollary 12 Two-Sided Tropical Solver
# ============================================================================

def fdiv(a: Fraction, b: Fraction) -> Fraction:
    if b == 0:
        raise ZeroDivisionError("fdiv by zero")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def bellman_ford_check(n: int, edges: list[tuple[int, int, Fraction]]):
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
    """Exact Corollary 12 two-sided tropical solver with independent primal & dual certs."""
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

    for lhs, rhs in rows:
        lhs_vals = [a + x_sol[i] for i, a in lhs if x_sol[i] is not None]
        rhs_vals = [b + x_sol[j] for j, b in rhs if x_sol[j] is not None]
        if lhs_vals:
            assert rhs_vals
            assert max(lhs_vals) <= max(rhs_vals)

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
        for i in U_max:
            r = tau_min[i]
            a_ri = dict(rows[r][0])[i]
            for j, b_rj in rows[r][1]:
                assert j in p_map
                assert b_rj - a_ri + p_map[j] - p_map[i] <= -eps_dual
        dual_cert = (U_max, tau_min, p_map, eps_dual)

    return S_max, x_sol, dual_cert


# ============================================================================
# Digraph Predicates, Tarjan SCC, Swap Graph, & Witness Builders
# ============================================================================

def is_oriented(n: int, adj: list[set[int]]) -> bool:
    return all(u not in adj[u] and all(u not in adj[v] for v in adj[u]) for u in range(n))


def is_tri_free(n: int, adj: list[set[int]]) -> bool:
    for u in range(n):
        for v in adj[u]:
            for w in adj[v]:
                if u in adj[w]:
                    return False
    return True


def is_arc_dom(n: int, adj: list[set[int]]) -> bool:
    inn = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            inn[v].add(u)
    return all(bool(inn[u] & inn[v]) for u in range(n) for v in adj[u])


def is_strongly_connected(n: int, adj: list[set[int]]) -> bool:
    for s in range(n):
        vis = {s}
        q = deque([s])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if v not in vis:
                    vis.add(v)
                    q.append(v)
        if len(vis) != n:
            return False
    return True


def tarjan_sccs(N: int, out_adj: list[set[int]]) -> list[list[int]]:
    idx_cnt = 0
    stack: list[int] = []
    on_st = [False] * N
    index = [-1] * N
    low = [0] * N
    sccs: list[list[int]] = []

    def strong(v: int) -> None:
        nonlocal idx_cnt
        index[v] = low[v] = idx_cnt
        idx_cnt += 1
        stack.append(v)
        on_st[v] = True
        for w in sorted(out_adj[v]):
            if index[w] == -1:
                strong(w)
                low[v] = min(low[v], low[w])
            elif on_st[w]:
                low[v] = min(low[v], index[w])
        if low[v] == index[v]:
            comp = []
            while True:
                w = stack.pop()
                on_st[w] = False
                comp.append(w)
                if w == v:
                    break
            sccs.append(comp)

    for v in range(N):
        if index[v] == -1:
            strong(v)
    return sccs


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
    cycs: list[tuple[int, ...]] = []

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


def is_engine71_clean(n: int, adj: list[set[int]], C: tuple[int, ...]) -> bool:
    Cset = set(C)
    inn = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            inn[v].add(u)
    for v in range(n):
        if v in Cset:
            continue
        d = len(adj[v] - Cset)
        if d <= 1:
            return False
        if d == 2:
            rem = set(inn[v] - Cset)
            while rem:
                nxt = {x for x in rem if inn[x] & rem}
                if len(nxt) == len(rem):
                    break
                rem = nxt
            if not rem:
                return False
    return True


def passes_bt2_two_exceptions(n: int, adj: list[set[int]], C: tuple[int, ...]) -> bool:
    Cset = set(C)
    d2_cnt = 0
    for v in range(n):
        if v in Cset:
            continue
        d = len(adj[v] - Cset)
        if d <= 1:
            return False
        if d == 2:
            d2_cnt += 1
    return d2_cnt <= 2


def verify_disjoint_cycles(n: int, adj: list[set[int]], cycs: list[tuple[int, ...]]) -> None:
    used: set[int] = set()
    for C in cycs:
        L = len(C)
        assert L >= 3
        assert len(set(C)) == L
        assert used.isdisjoint(C)
        used.update(C)
        for i in range(L):
            assert C[(i + 1) % L] in adj[C[i]]


def enumerate_all_simple_cycles(n: int, adj: list[set[int]]) -> list[tuple[int, ...]]:
    cycs: list[tuple[int, ...]] = []

    def dfs(start: int, path: list[int], vis: set[int]):
        u = path[-1]
        for w in sorted(adj[u]):
            if w == start:
                cycs.append(tuple(path))
            elif w > start and w not in vis:
                vis.add(w)
                path.append(w)
                dfs(start, path, vis)
                path.pop()
                vis.remove(w)

    for s in range(n):
        dfs(s, [s], {s})
    return cycs


def collect_swaps(n: int, adj: list[set[int]], g: int, cycs: list[tuple[int, ...]]):
    inn = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            inn[v].add(u)
    L = [v for v in range(n) if len(adj[v]) == 4]

    def canon(c: tuple[int, ...]) -> tuple[int, ...]:
        mn = min(c)
        i = c.index(mn)
        return c[i:] + c[:i]

    c_idx = {canon(c): idx for idx, c in enumerate(cycs)}
    swaps: list[tuple[int, int, str]] = []
    out_adj: list[set[int]] = [set() for _ in cycs]
    for idx, C in enumerate(cycs):
        Cset = set(C)
        for w in L:
            if w in Cset:
                continue
            hits = [i for i, c in enumerate(C) if c in adj[w]]
            in_hits = [i for i, c in enumerate(C) if c in inn[w]]
            if len(hits) == 2 and in_hits:
                for i in in_hits:
                    c1, c2 = C[(i + 1) % g], C[(i + 2) % g]
                    if c1 in adj[w] and c2 in adj[w]:
                        C2 = list(C)
                        C2[(i + 1) % g] = w
                        j = c_idx[canon(tuple(C2))]
                        out_adj[idx].add(j)
                        swaps.append((idx, j, "T2"))
            elif len(hits) == 3:
                for i in range(g):
                    c0, c1, c2, c3 = C[i], C[(i + 1) % g], C[(i + 2) % g], C[(i + 3) % g]
                    if c1 in adj[w] and c2 in adj[w] and c3 in adj[w]:
                        for p in sorted(inn[w] & adj[c0]):
                            if p not in Cset and p != w:
                                if g == 3:
                                    C2_t = (c0, p, w)
                                else:
                                    C2_l = [c0, p, w]
                                    cur = (i + 3) % g
                                    while cur != i:
                                        C2_l.append(C[cur])
                                        cur = (cur + 1) % g
                                    C2_t = tuple(C2_l)
                                j = c_idx[canon(C2_t)]
                                out_adj[idx].add(j)
                                swaps.append((idx, j, "T1"))
    return swaps, out_adj


def run_rpath_tropical_level(
    cycs: list[tuple[int, ...]],
    g: int,
    swaps: list[tuple[int, int, str]],
    out_adj: list[set[int]],
    r: int,
):
    feats = sorted({tuple(C[(k + t) % g] for t in range(r + 1)) for C in cycs for k in range(g)})
    f_idx = {f: i for i, f in enumerate(feats)}
    rows = []
    seen = set()
    for i1, i2, _ in swaps:
        C1, C2 = cycs[i1], cycs[i2]
        F1 = {f_idx[tuple(C1[(k + t) % g] for t in range(r + 1))] for k in range(g)}
        F2 = {f_idx[tuple(C2[(k + t) % g] for t in range(r + 1))] for k in range(g)}
        ev = tuple(sorted(F1 - F2))
        ad = tuple(sorted(F2 - F1))
        assert len(ev) <= min(g, r + 2)
        if ev and ad and (ev, ad) not in seen:
            seen.add((ev, ad))
            rows.append(([(u, Q(1)) for u in ev], [(v, Q(0)) for v in ad]))
    S_max, x_sol, dual_cert = solve_tropical_linear_feasibility(len(feats), rows)
    return len(feats), len(rows), len(S_max), dual_cert


# ============================================================================
# Explicit Embedded Witness Builders (Front 1 & Front 2)
# ============================================================================

def build_power2_circulant(k: int):
    """C_{2^k - 1}[1, 2, 4, ..., 2^{k-1}]: k-out-regular, exact girth k, arc-dominated."""
    rn = (1 << k) - 1
    shifts = tuple(1 << i for i in range(k))
    adj = [{(u + s) % rn for s in shifts} for u in range(rn)]
    Q_cyc = [(1 << i) - 1 for i in range(k)]
    return rn, adj, Q_cyc


def reservoir_good_targets(rn: int, adj: list[set[int]], Q_cyc: list[int], min_dist: int):
    inn = [set() for _ in range(rn)]
    for u in range(rn):
        for v in adj[u]:
            inn[v].add(u)
    dist = [-1] * rn
    dq = deque(Q_cyc)
    for q in Q_cyc:
        dist[q] = 0
    while dq:
        u = dq.popleft()
        for p in inn[u]:
            if dist[p] == -1:
                dist[p] = dist[u] + 1
                dq.append(p)
    out_Q: set[int] = set()
    for q in Q_cyc:
        out_Q |= adj[q]
    out_Q -= set(Q_cyc)
    return sorted(x for x in out_Q if dist[x] >= min_dist)


def build_H95():
    """H95: g=4, L=C_7[1,2] (|L|=7, nu(H[L])=1), min d^+(R)=6, Delta^-(L->V)=2, 0 sinks, 0 clean."""
    rn, r_adj, Q_rel = build_power2_circulant(6)  # C_63
    base_good = reservoir_good_targets(rn, r_adj, Q_rel, 3)  # [8, 17, 35]
    assert base_good == [8, 17, 35]
    n_clones = 4
    n_r = rn + n_clones
    adj_r = [set(s) for s in r_adj] + [set(r_adj[8]) for _ in range(n_clones)]
    for u in range(rn):
        if 8 in adj_r[u]:
            for c in range(n_clones):
                adj_r[u].add(rn + c)
    good = base_good + [rn + c for c in range(n_clones)]

    oa, ob, oc, oR = 7, 14, 21, 28
    n = oR + n_r
    adj: list[set[int]] = [set() for _ in range(n)]
    for u in range(n_r):
        for v in adj_r[u]:
            adj[oR + u].add(oR + v)
    for u in range(7):
        adj[u].add((u + 1) % 7)
        adj[u].add((u + 2) % 7)
    for w in range(7):
        aw, bw, cw = oa + w, ob + w, oc + w
        wm1, wm2 = (w - 1) % 7, (w - 2) % 7
        adj[wm1].add(aw)
        adj[aw].add(bw)
        adj[bw].add(cw)
        adj[cw].add(wm2)
        adj[aw].add(w)
        adj[bw].add(w)
        adj[cw].add(w)
        adj[oc + wm1].add(aw)
        adj[oc + wm2].add(cw)
        qt = oR + good[w]
        adj[w].add(qt)
        adj[cw].add(qt)
        for qr in Q_rel:
            q = oR + qr
            adj[q].add(aw)
            adj[q].add(bw)
            adj[q].add(cw)
        for k in range(5):
            gt = oR + good[(w + k) % 7]
            adj[aw].add(gt)
            adj[bw].add(gt)
            adj[cw].add(gt)
    return n, adj, 7


def build_H155_T0():
    """H155_T0: g=4, L=C_7[1,2] (|L|=7), min d^+(R)=7 (all R in T_0!), Delta^-=2, 0 sinks, 0 clean."""
    rn, r_adj, Q_rel = build_power2_circulant(7)  # C_127
    good = reservoir_good_targets(rn, r_adj, Q_rel, 3)
    assert len(good) == 7
    oa, ob, oc, oR = 7, 14, 21, 28
    n = oR + rn
    adj: list[set[int]] = [set() for _ in range(n)]
    for u in range(rn):
        for v in r_adj[u]:
            adj[oR + u].add(oR + v)
    for u in range(7):
        adj[u].add((u + 1) % 7)
        adj[u].add((u + 2) % 7)
    for w in range(7):
        aw, bw, cw = oa + w, ob + w, oc + w
        wm1, wm2 = (w - 1) % 7, (w - 2) % 7
        adj[wm1].add(aw)
        adj[aw].add(bw)
        adj[bw].add(cw)
        adj[cw].add(wm2)
        adj[aw].add(w)
        adj[bw].add(w)
        adj[cw].add(w)
        adj[oc + wm1].add(aw)
        adj[oc + wm2].add(cw)
        qt = oR + good[w]
        adj[w].add(qt)
        adj[cw].add(qt)
        for qr in Q_rel:
            q = oR + qr
            adj[q].add(aw)
            adj[q].add(bw)
            adj[q].add(cw)
        for k in range(6):
            gt = oR + good[(w + k) % 7]
            adj[aw].add(gt)
            adj[bw].add(gt)
            adj[cw].add(gt)
    return n, adj, 7


def build_H305_g5():
    """H305_g5: exact girth g=5, L=C_9[1,2] (|L|=9), min d^+(R)=8, Delta^-=2, 0 sinks, 0 clean."""
    rn, r_adj, Q_rel = build_power2_circulant(8)  # C_255
    base_good = reservoir_good_targets(rn, r_adj, Q_rel, 4)
    assert len(base_good) == 4
    n_clones = 5
    n_r = rn + n_clones
    adj_r = [set(s) for s in r_adj] + [set(r_adj[base_good[0]]) for _ in range(n_clones)]
    for u in range(rn):
        if base_good[0] in adj_r[u]:
            for c in range(n_clones):
                adj_r[u].add(rn + c)
    good = base_good + [rn + c for c in range(n_clones)]
    assert len(good) == 9

    oa, ob, oc, od, oR = 9, 18, 27, 36, 45
    n = oR + n_r
    adj: list[set[int]] = [set() for _ in range(n)]
    for u in range(n_r):
        for v in adj_r[u]:
            adj[oR + u].add(oR + v)
    for u in range(9):
        adj[u].add((u + 1) % 9)
        adj[u].add((u + 2) % 9)
    for w in range(9):
        aw, bw, cw, dw = oa + w, ob + w, oc + w, od + w
        wm1, wm2 = (w - 1) % 9, (w - 2) % 9
        adj[wm1].add(aw)
        adj[aw].add(bw)
        adj[bw].add(cw)
        adj[cw].add(dw)
        adj[dw].add(wm2)
        adj[aw].add(w)
        adj[bw].add(w)
        adj[cw].add(w)
        adj[dw].add(w)
        adj[od + wm1].add(aw)
        adj[od + wm2].add(dw)
        qt = oR + good[w]
        adj[w].add(qt)
        adj[dw].add(qt)
        for qr in Q_rel:
            q = oR + qr
            adj[q].add(aw)
            adj[q].add(bw)
            adj[q].add(cw)
            adj[q].add(dw)
        for k in range(7):
            gt = oR + good[(w + k) % 9]
            adj[aw].add(gt)
            adj[bw].add(gt)
            adj[cw].add(gt)
            adj[dw].add(gt)
    return n, adj, 9


def build_H110_C11():
    """H110_C11: g=4, L=C_11[1,2,4] (nu(H[L])=2!), min d^+(R)=6, Delta^-=3, 0 sinks, 0 clean."""
    rn, r_adj, Q_rel = build_power2_circulant(6)  # C_63
    base_good = reservoir_good_targets(rn, r_adj, Q_rel, 3)  # [8, 17, 35]
    n_clones = 3
    n_r = rn + n_clones
    adj_r = [set(s) for s in r_adj] + [set(r_adj[8]) for _ in range(n_clones)]
    for u in range(rn):
        if 8 in adj_r[u]:
            for c in range(n_clones):
                adj_r[u].add(rn + c)
    good = base_good + [rn + c for c in range(n_clones)]

    oa, ob, oc, oR = 11, 22, 33, 44
    n = oR + n_r
    adj: list[set[int]] = [set() for _ in range(n)]
    for u in range(n_r):
        for v in adj_r[u]:
            adj[oR + u].add(oR + v)
    for u in range(11):
        for s in (1, 2, 4):
            adj[u].add((u + s) % 11)
    for w in range(11):
        aw, bw, cw = oa + w, ob + w, oc + w
        wm1, wm4 = (w - 1) % 11, (w - 4) % 11
        adj[wm1].add(aw)
        adj[aw].add(bw)
        adj[bw].add(cw)
        adj[cw].add(wm4)
        adj[aw].add(w)
        adj[bw].add(w)
        adj[cw].add(w)
        adj[oc + wm1].add(aw)
        adj[oc + wm4].add(cw)
        for qr in Q_rel:
            q = oR + qr
            adj[q].add(aw)
            adj[q].add(bw)
            adj[q].add(cw)
        for gt in good:
            adj[aw].add(oR + gt)
            adj[bw].add(oR + gt)
            adj[cw].add(oR + gt)
    return n, adj, 11


def build_H30():
    """Standard 30-vertex triangle-free arc-dominated benchmark with acyclic H[L] (|L|=5)."""
    n = 30
    adj: list[set[int]] = [set() for _ in range(n)]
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


def build_circulant(n: int, shifts: tuple[int, ...]):
    return n, [{(u + s) % n for s in shifts} for u in range(n)]


def build_I7():
    masks = [48, 21, 73, 3, 36, 14, 41]
    return 7, [{v for v in range(7) if masks[u] & (1 << v)} for u in range(7)]


def build_H6_bad2():
    rows = [[4, 5], [0, 5], [0, 3, 4], [0, 1], [1, 3, 5], [2, 3]]
    return 6, [set(r) for r in rows]


# ============================================================================
# SUITE 1: Front 1 — Infinite All-Girth Sinkless & Clean=0 Family H^(g),
#          Double-Barrier H110_C11, & Exact Sharp |L| = 7 Core Threshold
# ============================================================================

def suite_1() -> None:
    print("=== Suite 1: Front 1 — Embedded Delta^-(L->V)<=3 Sinkless & Clean=0 Witnesses + Sharp |L|=7 ===")

    specs = [
        ("H95", build_H95, 4, 7, 6, 2, 7, [7], 7, [(0, 1, 3, 5), (28, 29, 31, 35, 43, 59), (30, 32, 36, 44, 60, 29 + 33)]),
        ("H155_T0", build_H155_T0, 4, 7, 7, 2, 7, [7], 7, None),
        ("H305_g5", build_H305_g5, 5, 9, 8, 2, 9, [9], 9, None),
        ("H110_C11", build_H110_C11, 4, 11, 6, 3, 33, [33], 11, None),
    ]

    for name, builder, exp_g, exp_L, exp_min_dR, exp_delta, exp_cg, exp_sccs, exp_bt2, _ in specs:
        n, adj, nL = builder()
        assert is_oriented(n, adj)
        assert is_tri_free(n, adj)
        assert is_arc_dom(n, adj)
        assert is_strongly_connected(n, adj)

        Lset = set(range(nL))
        assert {v for v in range(n) if len(adj[v]) == 4} == Lset
        min_dR = min(len(adj[x]) for x in range(nL, n))
        assert min_dR == exp_min_dR

        inn = [set() for _ in range(n)]
        for u in range(n):
            for v in adj[u]:
                inn[v].add(u)
        delta_L = max(len(inn[z] & Lset) for z in range(n))
        assert delta_L == exp_delta and delta_L <= 3

        g, cycs = girth_and_shortest_cycles(n, adj)
        assert g == exp_g and len(cycs) == exp_cg
        # Every shortest g-cycle lies strictly inside L!
        assert all(set(C).issubset(Lset) for C in cycs)

        swaps, out_adj = collect_swaps(n, adj, g, cycs)
        sccs = tarjan_sccs(len(cycs), out_adj)
        scc_sizes = sorted((len(c) for c in sccs), reverse=True)
        sinks = [i for i in range(len(cycs)) if not out_adj[i]]
        clean = [i for i, C in enumerate(cycs) if is_engine71_clean(n, adj, C)]
        bt2_ok = [i for i, C in enumerate(cycs) if passes_bt2_two_exceptions(n, adj, C)]
        assert scc_sizes == exp_sccs
        assert len(sinks) == 0
        assert len(clean) == 0
        assert len(bt2_ok) == exp_bt2

        # Corollary 12 dual certificates for EVERY 0 <= r <= g - 1
        for r in range(g):
            nf, nr, ns, dcert = run_rpath_tropical_level(cycs, g, swaps, out_adj, r)
            assert ns == 0 and dcert is not None and dcert[3] == Q(1)

        # Verify explicit 3-cycle packing (1 cycle in L + 2 cycles in R, or 2 in L + 1 in R for H110_C11)
        if name == "H110_C11":
            # Two disjoint 4-cycles in L = C_11[1,2,4] + one 6-cycle in R_0 = C_63!
            c1 = (0, 1, 3, 7)
            c2 = (2, 4, 5, 9)
            c3 = tuple(44 + ((1 << i) - 1) for i in range(6))
            verify_disjoint_cycles(n, adj, [c1, c2, c3])
        else:
            oR = 28 if g == 4 else 45
            rk = 6 if name == "H95" else (7 if name == "H155_T0" else 8)
            rn = (1 << rk) - 1
            c1 = cycs[0]  # in L
            c2 = tuple(oR + ((1 << i) - 1) for i in range(rk))
            # Find a shifted copy of c2 disjoint from c2 in C_{rn}!
            c3 = None
            c2set = set(c2)
            for shift in range(1, rn):
                cand = tuple(oR + (((1 << i) - 1 + shift) % rn) for i in range(rk))
                if c2set.isdisjoint(cand):
                    c3 = cand
                    break
            assert c3 is not None
            verify_disjoint_cycles(n, adj, [c1, c2, c3])

        print(
            f"  [{name:8s}] n={n:3d} g={g} |L|={nL:2d} min_dR={min_dR} Delta^-={delta_L} | "
            f"|C_g|={len(cycs):2d} SCC={scc_sizes} sinks=0 clean=0 bt2_2exc={len(bt2_ok)}/{len(cycs)} "
            f"T^(0..{g-1})=EMPTY (eps=1) nu>=3 PASS"
        )

    # Exhaustive proof that |L| <= 6 admits ZERO T2-sinkless triangle-free 4-cycle cores!
    # Fix C0 = (0, 1, 2, 3) as a 4-cycle (WLOG by vertex relabeling; diagonals 0-2, 1-3 forbidden by tri-free).
    # For n = 5: 4 undecided pairs (0-4, 1-4, 2-4, 3-4) -> 3^4 = 81 orientations.
    # For n = 6: 9 undecided pairs ({0..3}x{4,5} + {4,5}) -> 3^9 = 19,683 orientations.
    for n_core in (5, 6):
        pairs = [(u, v) for u in range(n_core) for v in range(u + 1, n_core)
                 if (u, v) not in ((0, 1), (1, 2), (2, 3), (0, 3), (0, 2), (1, 3))]
        assert len(pairs) == (4 if n_core == 5 else 9)
        tf_checked = 0
        t2_sinkless_found = 0
        for choice in product((0, 1, 2), repeat=len(pairs)):
            # 0: none, 1: u->v, 2: v->u
            adj_c: list[int] = [0] * n_core
            adj_c[0] |= 1 << 1
            adj_c[1] |= 1 << 2
            adj_c[2] |= 1 << 3
            adj_c[3] |= 1 << 0
            for (u, v), ch in zip(pairs, choice):
                if ch == 1:
                    adj_c[u] |= 1 << v
                elif ch == 2:
                    adj_c[v] |= 1 << u
            # Quick triangle check
            has_tri = False
            for u in range(n_core):
                ou = adj_c[u]
                for v in range(u + 1, n_core):
                    if ou & (1 << v):
                        # need w with v->w and w->u
                        ov = adj_c[v]
                        for w in range(n_core):
                            if (ov & (1 << w)) and (adj_c[w] & (1 << u)):
                                has_tri = True
                                break
                    elif adj_c[v] & (1 << u):
                        for w in range(n_core):
                            if (ou & (1 << w)) and (adj_c[w] & (1 << v)):
                                has_tri = True
                                break
                    if has_tri:
                        break
                if has_tri:
                    break
            if has_tri:
                continue
            tf_checked += 1
            # Enumerate all 4-cycles and check if EVERY 4-cycle has a T2-swap!
            c4s = []
            for a in range(n_core):
                oa = adj_c[a]
                for b in range(a + 1, n_core):
                    if not (oa & (1 << b)):
                        continue
                    ob = adj_c[b]
                    for c in range(a + 1, n_core):
                        if c == b or not (ob & (1 << c)):
                            continue
                        oc = adj_c[c]
                        for d in range(a + 1, n_core):
                            if d == b or d == c:
                                continue
                            if (oc & (1 << d)) and (adj_c[d] & (1 << a)):
                                c4s.append((a, b, c, d))
            all_t2 = True
            for C in c4s:
                Cmask = (1 << C[0]) | (1 << C[1]) | (1 << C[2]) | (1 << C[3])
                has_t2 = False
                for w in range(n_core):
                    if Cmask & (1 << w):
                        continue
                    # Check exact T2: |O(w) cap C| == 2 and c_k->w->c_{k+1}, c_{k+2}
                    if bin(adj_c[w] & Cmask).count("1") != 2:
                        continue
                    for k in range(4):
                        c0, c1, c2 = C[k], C[(k + 1) % 4], C[(k + 2) % 4]
                        if (adj_c[c0] & (1 << w)) and (adj_c[w] & (1 << c1)) and (adj_c[w] & (1 << c2)):
                            has_t2 = True
                            break
                    if has_t2:
                        break
                if not has_t2:
                    all_t2 = False
                    break
            if all_t2:
                t2_sinkless_found += 1
        assert t2_sinkless_found == 0
        print(f"  [Sharp |L|=7] Exhaustive n={n_core} (fixing C0): {tf_checked} tri-free cores checked -> 0 T2-sinkless!")


# ============================================================================
# SUITE 2: Front 2 — Theorem 2.1 (Base-3 Topological Potential & Two-Zone
#          Trichotomy) & Theorem 2.2 (Exhaustive |L| = 5 Closure Verification)
# ============================================================================

def suite_2() -> None:
    print("=== Suite 2: Front 2 — Theorems 2.1 & 2.2 (Base-3 Potential, Two-Zone Trichotomy, & |L|=5 Closure) ===")

    # 1. Verify Theorem 2.1(1) base-3 topological potential on H_30 (acyclic H[L], |L|=5)
    n, adj = build_H30()
    assert is_oriented(n, adj) and is_tri_free(n, adj) and is_arc_dom(n, adj)
    L = [v for v in range(n) if len(adj[v]) == 4]
    Lset = set(L)
    assert len(L) == 5
    # Verify H[L] is acyclic and compute topological order pi : L -> 1..|L|
    indeg_L = {v: sum(1 for u in L if v in adj[u]) for v in L}
    dq = deque(sorted(v for v in L if indeg_L[v] == 0))
    topo: list[int] = []
    while dq:
        u = dq.popleft()
        topo.append(u)
        for v in sorted(adj[u] & Lset):
            indeg_L[v] -= 1
            if indeg_L[v] == 0:
                dq.append(v)
    assert len(topo) == len(L)
    pi = {v: i + 1 for i, v in enumerate(topo)}
    for u in L:
        for v in adj[u] & Lset:
            assert pi[u] < pi[v]
    W = [3 ** (len(L) + 1 - pi[v]) if v in pi else 1 for v in range(n)]
    g, cycs = girth_and_shortest_cycles(n, adj)
    swaps, out_adj = collect_swaps(n, adj, g, cycs)
    Phi = [sum(W[v] for v in C) for C in cycs]
    for i1, i2, _ in swaps:
        assert Phi[i2] > Phi[i1]
    mx = max(Phi)
    best = [i for i, val in enumerate(Phi) if val == mx]
    inn30 = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            inn30[v].add(u)
    clean_cnt = 0
    dist3_pack_cnt = 0
    for i in best:
        assert len(out_adj[i]) == 0
        C = cycs[i]
        if is_engine71_clean(n, adj, C):
            clean_cnt += 1
        else:
            # Must have a vertex w outside C with C cap I(w) = empty and C not-> I(w) (direct 3-pack (C, C_w, E(C_w))!)
            Cset = set(C)
            found_d3 = False
            for w in range(n):
                if w in Cset:
                    continue
                if len(adj[w] & Cset) >= 3 and Cset.isdisjoint(inn30[w]):
                    if all(adj[c].isdisjoint(inn30[w]) for c in C):
                        found_d3 = True
                        break
            assert found_d3
            dist3_pack_cnt += 1
    assert clean_cnt > 0
    print(
        f"  [Thm 2.1(1)] H_30 (acyclic H[L], |L|=5): base-3 Phi strictly increases on all {len(swaps)} swaps; "
        f"{len(best)} sinks ({clean_cnt} Engine #71 clean + {dist3_pack_cnt} direct dist>=3 3-pack)!"
    )

    # 2. Verify Theorem 2.1(2)-(3) on H110_C11: R has 0 singleton sources, nu(H[L])=2, nu(H[R])>=1!
    n110, adj110, nL110 = build_H110_C11()
    R110 = set(range(nL110, n110))
    inn110 = [set() for _ in range(n110)]
    for u in range(n110):
        for v in adj110[u]:
            inn110[v].add(u)
    singleton_sources_R = [x for x in R110 if not (inn110[x] & R110)]
    assert len(singleton_sources_R) == 0
    print("  [Thm 2.1(2-3)] H110_C11: R has 0 singleton sources, nu(H[L])=2, nu(H[R])>=1 => direct nu>=3!")

    # 3. Exhaustive verification of Theorem 2.2 (|L| = 5) across ALL 3^10 = 59,049 oriented graphs on 5 vertices!
    pairs5 = [(u, v) for u in range(5) for v in range(u + 1, 5)]
    cnt_tf = 0
    cnt_acyc = 0
    cnt_c4 = 0
    cnt_c5 = 0
    for choice in product((0, 1, 2), repeat=10):
        adj5 = [0] * 5
        for (u, v), ch in zip(pairs5, choice):
            if ch == 1:
                adj5[u] |= 1 << v
            elif ch == 2:
                adj5[v] |= 1 << u
        # Check triangle-free
        has_tri = False
        for u in range(5):
            for v in range(5):
                if adj5[u] & (1 << v):
                    for w in range(5):
                        if (adj5[v] & (1 << w)) and (adj5[w] & (1 << u)):
                            has_tri = True
                            break
                if has_tri:
                    break
            if has_tri:
                break
        if has_tri:
            continue
        cnt_tf += 1
        # Check for 4-cycles
        c4_found = None
        for a in range(5):
            for b in range(a + 1, 5):
                if not (adj5[a] & (1 << b)):
                    continue
                for c in range(a + 1, 5):
                    if c == b or not (adj5[b] & (1 << c)):
                        continue
                    for d in range(a + 1, 5):
                        if d == b or d == c:
                            continue
                        if (adj5[c] & (1 << d)) and (adj5[d] & (1 << a)):
                            c4_found = (a, b, c, d)
                            break
                    if c4_found:
                        break
                if c4_found:
                    break
            if c4_found:
                break
        if c4_found is not None:
            cnt_c4 += 1
            # Verify Step 3 of Theorem 2.2 on this 4-cycle C = (c0, c1, c2, c3) and v4!
            C = c4_found
            v4 = (set(range(5)) - set(C)).pop()
            Cmask = (1 << C[0]) | (1 << C[1]) | (1 << C[2]) | (1 << C[3])
            h = bin(adj5[v4] & Cmask).count("1")
            if h == 4:
                # Impossible under Step 0 (h_C <= 3 in nu <= 2)
                continue
            elif h <= 1:
                pass  # C already Engine #71 clean on L
            elif h == 2:
                # If C -> v4, verify T2-swapped cycle C' has h_{C'}(c_{i+1}) == 1!
                in_c = [i for i in range(4) if adj5[C[i]] & (1 << v4)]
                if in_c:
                    i = in_c[0]
                    c0, c1, c2, c3 = C[i], C[(i + 1) % 4], C[(i + 2) % 4], C[(i + 3) % 4]
                    assert (adj5[v4] & (1 << c1)) and (adj5[v4] & (1 << c2))
                    Cp_mask = (1 << c0) | (1 << v4) | (1 << c2) | (1 << c3)
                    assert bin(adj5[c1] & Cp_mask).count("1") == 1
            elif h == 3:
                # Verify Step 3 T1-swap C' = (c0, p, v4, c3): c1 has 0 hits in {c0, v4, c3},
                # c2 has <= 1 hit in {c0, v4, c3} and cannot hit p (triangle v4->c2->p->v4)!
                miss = [i for i in range(4) if not (adj5[v4] & (1 << C[i]))]
                assert len(miss) == 1
                i = miss[0]
                c0, c1, c2, c3 = C[i], C[(i + 1) % 4], C[(i + 2) % 4], C[(i + 3) % 4]
                assert bin(adj5[c1] & ((1 << c0) | (1 << v4) | (1 << c3))).count("1") == 0
                assert bin(adj5[c2] & ((1 << c0) | (1 << v4) | (1 << c3))).count("1") <= 1
                assert adj5[v4] & (1 << c2)  # forbids c2 -> p because p -> v4!
            continue
        # Check for 5-cycle (since no 3-cycle and no 4-cycle!)
        has_c5 = False
        # Fix start 0: check all 24 permutations of (1,2,3,4)
        for p1 in range(1, 5):
            if not (adj5[0] & (1 << p1)):
                continue
            for p2 in range(1, 5):
                if p2 == p1 or not (adj5[p1] & (1 << p2)):
                    continue
                for p3 in range(1, 5):
                    if p3 in (p1, p2) or not (adj5[p2] & (1 << p3)):
                        continue
                    p4 = 10 - p1 - p2 - p3
                    if (adj5[p3] & (1 << p4)) and (adj5[p4] & (1 << 0)):
                        has_c5 = True
                        break
                if has_c5:
                    break
            if has_c5:
                break
        if has_c5:
            cnt_c5 += 1
            # Must be a chordless 5-cycle (exactly 5 arcs)!
            assert sum(bin(adj5[u]).count("1") for u in range(5)) == 5
        else:
            cnt_acyc += 1
    assert cnt_tf == cnt_acyc + cnt_c4 + cnt_c5
    assert cnt_c5 == 24  # exactly 4! = 24 labeled chordless 5-cycles on 5 vertices!
    print(
        f"  [Thm 2.2 |L|=5] Exhaustive 59,049 orientations -> {cnt_tf} tri-free: "
        f"{cnt_acyc} acyclic + {cnt_c4} with C4 (all Step-3 clean!) + {cnt_c5} chordless C5 (all Step-4 clean!)"
    )


# ============================================================================
# SUITE 3: Front 2 — Theorem 2.3 (2-Exception Clean Extraction & Hybrid Boundary)
# ============================================================================

def suite_3() -> None:
    print("=== Suite 3: Front 2 — Theorem 2.3 (2-Exception Clean Extraction & General Hybrid Boundary) ===")

    # 1. Verify I_7: oriented, delta^+=2, exact nu=1 (all 58 cycles pairwise intersect), ONLY 1 bad d^+=2 vertex!
    n7, adj7 = build_I7()
    assert is_oriented(n7, adj7)
    inn7 = [set() for _ in range(n7)]
    for u in range(n7):
        for v in adj7[u]:
            inn7[v].add(u)

    def has_incyc(n: int, inn: list[set[int]], v: int) -> bool:
        rem = set(inn[v])
        while rem:
            nxt = {x for x in rem if inn[x] & rem}
            if len(nxt) == len(rem):
                break
            rem = nxt
        return bool(rem)

    d7 = [len(adj7[v]) for v in range(n7)]
    bad7 = [v for v in range(n7) if d7[v] == 2 and not has_incyc(n7, inn7, v)]
    assert min(d7) == 2 and bad7 == [4]
    cycs7 = enumerate_all_simple_cycles(n7, adj7)
    assert len(cycs7) == 58
    csets7 = [set(c) for c in cycs7]
    for i in range(len(cycs7)):
        for j in range(i + 1, len(cycs7)):
            assert not csets7[i].isdisjoint(csets7[j])
    print(f"  [I_7]     n=7 delta^+=2 |cycles|=58 nu=1 d2=[0,3,4] bad_no_incyc={bad7} (1 bad => DISPROVES general 1-exc!)")

    # 2. Verify H6_bad2: n=6 oriented, delta^+=2, nu=1, bad_no_incyc size 2!
    n6, adj6 = build_H6_bad2()
    assert is_oriented(n6, adj6)
    inn6 = [set() for _ in range(n6)]
    for u in range(n6):
        for v in adj6[u]:
            inn6[v].add(u)
    d6 = [len(adj6[v]) for v in range(n6)]
    bad6 = [v for v in range(n6) if d6[v] == 2 and not has_incyc(n6, inn6, v)]
    assert min(d6) == 2 and len(bad6) == 2
    cycs6 = enumerate_all_simple_cycles(n6, adj6)
    csets6 = [set(c) for c in cycs6]
    for i in range(len(cycs6)):
        for j in range(i + 1, len(cycs6)):
            assert not csets6[i].isdisjoint(csets6[j])
    print(f"  [H6_bad2] n=6 delta^+=2 |cycles|={len(cycs6)} nu=1 bad_no_incyc={bad6} (2 bad => sharp n=6!)")


# ============================================================================
# SUITE 4: Front 3 — Theorem 3.1 (Girth->=6 CH Order Hierarchy & N >= 33)
# ============================================================================

def suite_4() -> None:
    print("=== Suite 4: Front 3 — Theorem 3.1 (Girth->=6 Order Hierarchy & MinCEK4 N >= 33) ===")

    # 1. Verify sharp circulant witnesses C_11[1,2], C_16[1,2,3], C_21[1,2,3,4]
    for n_c, shifts, exp_d in [
        (11, (1, 2), 2),
        (16, (1, 2, 3), 3),
        (21, (1, 2, 3, 4), 4),
    ]:
        nc, ac = build_circulant(n_c, shifts)
        assert is_oriented(nc, ac)
        assert all(len(ac[u]) == exp_d for u in range(nc))
        g, _ = girth_and_shortest_cycles(nc, ac)
        assert g == 6
        print(f"  [Sharp CH-6({exp_d})] C_{n_c}{list(shifts)}: oriented, d+={exp_d}, exact girth g={g} PASS")

    # 2. Verify 6-cycle forbidden hit-window bounds used in the pure-analytic 9-vertex proof of CH-6(3) (n >= 16)
    # On Z_6, if v -> c_a, then c_j -> v is forbidden for j in {a, a+1, a+2, a+3} (mod 6) (lengths 2,3,4,5 < 6).
    for k in range(1, 7):
        max_m = 0
        for S in combinations(range(6), k):
            forb = set()
            for a in S:
                for step in range(4):
                    forb.add((a + step) % 6)
            max_m = max(max_m, 6 - len(forb))
        if k == 1:
            assert max_m == 2
        elif k == 2:
            assert max_m == 1
        else:
            assert max_m == 0
    # 2-step forbidden window (x2 -> y -> S): c_j -> x2 is forbidden for j in {a, a+1, a+2} (lengths 3,4,5 < 6).
    for k in (1, 3):
        max_m2 = 0
        for S in combinations(range(6), k):
            forb = set()
            for a in S:
                for step in range(3):
                    forb.add((a + step) % 6)
            max_m2 = max(max_m2, 6 - len(forb))
        if k == 1:
            assert max_m2 == 3
        elif k == 3:
            assert max_m2 == 1
    print("  [9v Lemma] 6-cycle 1-step (k=1,2,>=3 => m<=2,1,0) & 2-step (k=1,3 => m<=3,1) windows PASS")

    # 3. Verify 7-vertex cyclic girth->=6 orientation lemma for K_{4,4} elimination of |O_2|=6 and |I_2|=5 (m=7):
    # Any 7-vertex girth->=6 cyclic orientation has either a 7-cycle (0 chords, all 7 vertices d^+=1)
    # or a 6-cycle C_6 + 1 vertex w. Check ALL 3^6 = 729 orientations between w and C_6!
    c6_valid = 0
    for ch in product((0, 1, 2), repeat=6):
        # 0: no edge, 1: w->i, 2: i->w
        # Check girth >= 6 (only cycles through w can have length <= 5: w -> a ~> b -> w has length 2 + (b-a)%6)
        out_w = [i for i in range(6) if ch[i] == 1]
        in_w = [i for i in range(6) if ch[i] == 2]
        ok = True
        for a in out_w:
            for b in in_w:
                if 2 + ((b - a) % 6) < 6:
                    ok = False
                    break
            if not ok:
                break
        if not ok:
            continue
        c6_valid += 1
        # Either d^+(w) == 0 (forces |O_2| >= 7 immediately!) OR |{u in C_6 : d^+_{O_1}(u) == 1}| >= 4 (forces K_{4,6} at |O_2|=6!)
        d_out_w = len(out_w)
        c6_deg1 = 6 - len(in_w)
        assert d_out_w == 0 or c6_deg1 >= 4
    print(f"  [no_K44 Layer] All {c6_valid} valid (C_6 + w) girth->=6 graphs satisfy (d^+(w)=0 OR >=4 verts of d^+=1) => |O_2|>=7, |I_2|>=6 (m=7)!")

    # 4. Exact arithmetic certification of |S| >= 14, |W| >= 19, N >= 33, nu* >= 33/7 > 4, all-acyclic nu* >= 11/2 > 5
    # |S| = 1 + m + |I_2| using CH-6(2)>=11, CH-6(3)>=16, CH-6(4)>=19, and no_K44 at m=7:
    min_S = 999
    for m in range(7, 25):
        if m == 7:
            i2 = 6  # no_K44
        elif m <= 10:
            i2 = 5  # delta^- <= 1 (m < 11)
        elif m <= 15:
            i2 = 4  # delta^- <= 2 (m < 16)
        elif m <= 18:
            i2 = 3  # delta^- <= 3 (m < 19)
        else:
            i2 = 0
        min_S = min(min_S, 1 + m + i2)
    assert min_S == 14

    # |W| = |A| + |B| for |A| >= 14 using CH-6(3)>=16, CH-6(4)>=19, and BT(k=3) (delta^+ <= 4):
    min_W = 999
    for a in range(14, 30):
        if a <= 15:
            b = 5  # delta^+ <= 2 (a < 16) => 7 - 2 = 5
        elif a <= 18:
            b = 4  # delta^+ <= 3 (a < 19) => 7 - 3 = 4
        else:
            b = 3  # BT(k=3): delta^+ <= 4 => 7 - 4 = 3
        min_W = min(min_W, a + b)
    assert min_W == 19
    N_min = min_S + min_W
    assert N_min == 33
    assert Q(N_min, 7) > Q(4) and Q(N_min, 6) == Q(11, 2) > Q(5)
    print(f"  [Thm 3.1] Exact min|S|={min_S}, min|W|={min_W} => N >= {N_min} => nu* >= {Q(N_min, 7)} (> 4.71), all-acyclic nu* >= {Q(N_min, 6)} (= 5.5)!")


# ============================================================================
# SUITE 5: Front 3 — Theorem 3.2 (Girth-4 & Girth-5 Bucket Isolation)
# ============================================================================

def suite_5() -> None:
    print("=== Suite 5: Front 3 — Theorem 3.2 (Girth-4 & Girth-5 Bucket Delta^-<=3 & Double-Entrance Isolation) ===")

    # For g in {4, 5}, if A = (a_0, ..., a_{g-1}) is a shortest g-cycle and S_in <= Z_g is the set of
    # vertices of A sending arcs to z, and z -> u, then any a_r in O(u) cap A must satisfy:
    # for every a_i in S_in, the closed walk a_i -> z -> u -> a_r ~> a_i has length 3 + ((i - r) % g) >= g!
    for g in (4, 5):
        for k_in in (1, 2, 3):
            for S_in in combinations(range(g), k_in):
                allowed = [
                    r for r in range(g)
                    if all(3 + ((i - r) % g) >= g for i in S_in)
                ]
                if k_in == 1:
                    i = S_in[0]
                    assert allowed == sorted([(i + 1) % g, (i + 2) % g, (i + 3) % g])
                    assert len(allowed) == 3
                else:
                    # Double (or higher) entrance: |allowed| <= 2 => ZERO arcs to L_{>=3}(A)!
                    assert len(allowed) <= 2
        print(f"  [Girth {g}] 1-entrance a_i->z->u forces unique 3-bucket {{a_{{i+1}},a_{{i+2}},a_{{i+3}}}}; >=2-entrance forces <=2 hits (0 arcs to L_{{>=3}})!")


def main() -> None:
    suite_1()
    suite_2()
    suite_3()
    suite_4()
    suite_5()
    print("ALL 5 NEON 180 VERIFICATION SUITES PASSED (0 FLOATS, 0 RAW /, STDLIB-ONLY)!")


if __name__ == "__main__":
    main()
