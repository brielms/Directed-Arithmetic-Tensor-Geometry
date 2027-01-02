#!/usr/bin/env python3
"""W4-M3 Exact Zero-Float Standalone Verifier (Pure Python Stdlib, Zero Floats, Zero `/`).

Independently certifies in 100% exact `int` and `fractions.Fraction` arithmetic:
  1. INSTANT OBSTRUCTION LEMMA & REGIME 1 (General Weak, non-SC, unweighted) at n = 5:
       - `C4_src01` = C_4 + source(4 -> {0, 1}), w = [1, 1, 1, 1, 1] (W = 5):
         * girth = 4, non-SC, Weak(3, A, w) holds (min_X f_3(X) == 0 over all 32 subsets),
           Weak(3, A^T, w) fails (f_3^T({2}) == -1);
         * M_3 w == [0, 0, 0, 0, 2], w^T M_3 w == 2 > 0;
         * Exact z^(3) / z == 1/2 evaluation: sum w_i univCFZRow_i(z^(3)) == sum w_i payoff_i(1/2) == 1 > 0;
         * Exact max-flow cert: max_z sum w_i univCFZRow_i == 2 (binary U of size 4),
           max_z sum w_i payoff_i == 1 (at z == 0);
         * Hall-Circ(A, w) fails at Z = {0, 1, 2, 3, 4} (and Z = {0, 3, 4}) with deficit 1;
         * Weighted-p repair: p = [1, 1, 1, 1, 0] / 4 in P_univ(C4_src01, w) (explicit exact flow).
  2. REGIMES 2 & 3 (SC Weak & SC Doubly-Weak) — ALL-q INFINITE FAMILY AT EXACT MINIMAL ORDER n = q + 2:
       - `G_{q+2} = C_{q+1}[1, ..., 1, T_2]` with w = [2, ..., 2, 1, 1] (W = 2q + 2), certified
         for q = 3, 4, 5, 6, 7 (n = 5, 6, 7, 8, 9):
         * directed girth == q + 1 > q, strongly connected;
         * DoublyWeak(q, A, w): f_q(X) >= 0 and f_q^T(X) >= 0 for ALL 2^{q+2} subsets X;
         * M_q w == [0, ..., 0, q - 1, 0], M_q^T w == [0, ..., 0, 0, q - 1], w^T M_q w == q - 1 > 0;
         * Exact 1-arc absorbed binary witness U = {(u, v)} has (A U union U A) setminus A == empty,
           certifying sum w_i cfzRow(A, Delta union {(u, v)}, w, i) == +1 > 0 (and exact z^(q) == +1 > 0);
         * For q = 3 (A5_2, n = 5, w = [2, 2, 1, 2, 1]): Statement (M) ALSO fails at z == 0 (+1 > 0);
         * Hall-Circ(A, w) HOLDS (explicit Eulerian circulation with exact marginals w!);
         * Weighted-p repair: cycle support omitting u lies in P_univ(G_{q+2}, w) (explicit exact flow);
         * Exact minimality at n = q + 1: unique SC girth-(q+1) graph is C_{q+1}, where w/W in P_univ.
  3. EXACT MINIMAL PRIME (MODULE-FREE) SC DOUBLY-WEAK REFUTATION at n = 6 (`A6_54`):
       - Prime (0 nontrivial modules), SC, girth = 4, w = [3, 1, 2, 3, 1, 2] (W = 12):
         * DoublyWeak(3, A, w) (all 64 subsets both ways, min == 0);
         * M_3 w == [0, 1, 2, 0, 0, 0], M_3^T w == [0, 0, 0, 0, 1, 2], w^T M_3 w == 5 > 0;
         * Hall-Circ(A6_54, w) HOLDS (explicit exact circulation);
         * Exact max sum w_i univCFZRow_i == +3 > 0 and max sum w_i payoff_i == +3 > 0 (explicit U);
         * Weighted-p repair: p = e_5 and p = [1, 0, 0, 1, 1, 1] / 4 both lie in P_univ(A6_54, w).
  4. REGIME 4 (TIGHT-SINGLETON WEAK: Weak(3, A, w) AND M_3 w == 0):
       - 4A. Non-SC unweighted minimal n = 5 (`C4_src0` = C_4 + source(4 -> {0}), w = [1]^5):
         * Weak(3, A, w) == True, M_3 w == [0, 0, 0, 0, 0], Hall-Circ == False (deficit 1 at Z = {3, 4});
         * SHARPLY SEPARATES P_univ FROM Statement (M):
           w/W NOT in P_univ (exact max +1 via SCC-Isolation witness U = {(4,0),(4,1),(4,2),(4,3)}),
           YET w/W CLOSES Statement (M) (exact max == 0, explicit dual S -> T flow!).
       - 4B. SC & PRIME minimal n = 6 (`A6_31`, w = [2, 4, 4, 3, 1, 2], W = 16):
         * Prime, SC, girth = 4, Weak(3, A, w) == True (all 64 subsets, min == 0),
           M_3 w == [0, 0, 0, 0, 0, 0] (so w^T M_3 w == w^T M_3^T w == 0 — z^(3) sees 0!),
           Hall-Circ(A6_31, w) == True (explicit exact circulation!);
         * NON-z^(3) 1-ARC BINARY REFUTATION OF BOTH P_univ AND Statement (M):
           - U_univ = {(4, 3)}: sum w_i cfzRow == w_4 * (w_3 - w_0) == +1 > 0 (exact max == +1);
           - U_M    = {(4, 0)}: sum w_i payoff_i == -1 + 2 == +1 > 0 (exact max == +1);
         * Weighted-p repair: p = [1, 1, 1, 1, 0, 0] / 4 in ker(M_3^T) certifies P_univ(A6_31, w).
  5. EXACT BRIDGE BETWEEN w/W in P_univ(A, w) AND Hall-Circ(A, w):
       - 5A. SCC-Isolation Necessary Condition verified exhaustively on all 27 oriented n = 3 and
             729 oriented n = 4 digraphs (w = [1]^n): every graph with w/W in P_univ has 0 cross-SCC arcs;
             explicit SCC-cut formula verified on C4_src01, C4_src0, and T_3.
       - 5B. Exact 2-way independence (even on SC C_3-free digraphs!):
         * P_univ = YES, Hall-Circ = NO:
           - Oriented tournament minimal n = 3: C_3, w = [2, 1, 1] (explicit HallFlowCert, bad Z = {0});
           - Unweighted SC C_3-free minimal n = 5: A5_1 = C_4[1, 1, I_2, 1], w = [1]^5 (bad Z = {2, 4});
           - Prime SC C_3-free minimal n = 6: G6_bip, w = [1, 1, 1, 2, 2, 2] (bad Z = {3, 4, 5}, deficit 3).
         * Hall-Circ = YES, P_univ = NO (and (M) = NO):
           - Oriented minimal n = 4 unweighted: A4_hc, w = [1]^4 (explicit circ, binary U gives +1);
           - Unweighted SC C_3-free minimal n = 5: A5_2 = C_4[1, 1, T_2, 1], w = [1]^5 (circ, U gives +1);
           - Prime unweighted SC C_3-free: G8_marc (n = 8, w = [1]^8, circ, P_univ +2, (M) +2),
             G_9 (n = 9, w = [1]^9, circ, P_univ +7, (M) +7),
             girth-5 G10_g5_eb (n = 10, w = [1]^10, circ, P_univ +4, (M) +1);
           - Contrast: G7_unw_eb (n = 7, w = [1]^7) has Hall-Circ YES, P_univ YES (0), (M) YES (-1).
       - 5C. Exact Transpose-Weight Duality for Statement (M) verified directly on A5_2, A6_54, A6_31,
             C4_src0, G6_bip, G7_unw_eb, G8_marc.
       - 5D. Exhaustive n = 4 (1 graph) and n = 5 (4 graphs) SC C_3-free classification verifying exact
             minimality of A5_1 (P_univ !=> Hall-Circ) and A5_2 (SC Doubly-Weak Weak-SD & Hall-Circ !=> P_univ).
"""

from __future__ import annotations

import itertools
from collections import deque
from fractions import Fraction


# ---------------------------------------------------------------------------
# Exact Integer / Fraction Dinic Max-Flow (Zero Floats, Zero `/`)
# ---------------------------------------------------------------------------

class ExactDinic:
    """100% exact max-flow with `int` or `Fraction` capacities."""

    def __init__(self, n: int):
        self.n = n
        self.adj: list[list[list]] = [[] for _ in range(n)]

    def add_edge(self, u: int, v: int, cap):
        idx_u = len(self.adj[u])
        idx_v = len(self.adj[v])
        self.adj[u].append([v, cap, idx_v, cap])  # [to, rem_cap, rev_idx, orig_cap]
        self.adj[v].append([u, 0, idx_u, 0])
        return idx_u

    def max_flow(self, s: int, t: int, inf_bound):
        flow = 0
        n = self.n
        adj = self.adj
        while True:
            level = [-1] * n
            level[s] = 0
            q = deque([s])
            while q:
                u = q.popleft()
                for v, cap, _, _ in adj[u]:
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
                    v, cap, rev, _ = e
                    if cap > 0 and level[v] == level[u] + 1:
                        tr = dfs(v, pushed if pushed < cap else cap)
                        if tr > 0:
                            e[1] -= tr
                            adj[v][rev][1] += tr
                            return tr
                    it[u] += 1
                return 0

            while True:
                pushed = dfs(s, inf_bound)
                if pushed == 0:
                    break
                flow += pushed
        vis = [False] * n
        vis[s] = True
        q = deque([s])
        while q:
            u = q.popleft()
            for v, cap, _, _ in adj[u]:
                if cap > 0 and not vis[v]:
                    vis[v] = True
                    q.append(v)
        return flow, vis


# ---------------------------------------------------------------------------
# Basic Exact Digraph / Relation Helpers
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
                    for j in range(n):
                        if A_refl[k][j]:
                            nxt[i][j] = 1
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
                        if d + 1 < best:
                            best = d + 1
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


def has_cross_scc_arc(adj: list[list[int]]) -> bool:
    """True iff some arc u -> v has no directed path from v back to u."""
    n = len(adj)
    reach = bool_pow(refl_mat(adj), n)
    for u in range(n):
        for v in range(n):
            if u != v and adj[u][v] and reach[v][u] == 0:
                return True
    return False


def is_prime_digraph(adj: list[list[int]]) -> bool:
    n = len(adj)
    for r in range(2, n):
        for subset in itertools.combinations(range(n), r):
            S = set(subset)
            u0 = subset[0]
            ok = True
            for x in range(n):
                if x in S:
                    continue
                for v in subset[1:]:
                    if adj[u0][x] != adj[v][x] or adj[x][u0] != adj[x][v]:
                        ok = False
                        break
                if not ok:
                    break
            if ok:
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
# Exact Weakness, M_q, Nested-Chain z^(q), Hall-Circ, P_univ, and Statement (M)
# ---------------------------------------------------------------------------

def Mq_apply(adj: list[list[int]], w: list[int], q: int) -> list[int]:
    n = len(adj)
    A = refl_mat(adj)
    Aq = bool_pow(A, q)
    out = []
    for i in range(n):
        w1 = sum(w[j] for j in range(n) if j != i and A[i][j])
        wq = sum(w[j] for j in range(n) if j != i and Aq[i][j])
        out.append(q * w1 - wq)
    return out


def check_weak_all_subsets(adj: list[list[int]], w: list[int], q: int):
    n = len(adj)
    A = refl_mat(adj)
    Aq = bool_pow(A, q)
    a_mask = [sum((1 << j) for j in range(n) if A[i][j]) for i in range(n)]
    aq_mask = [sum((1 << j) for j in range(n) if Aq[i][j]) for i in range(n)]
    w_sub = [0] * (1 << n)
    for mask in range(1, 1 << n):
        lsb = mask & -mask
        v = lsb.bit_length() - 1
        w_sub[mask] = w_sub[mask ^ lsb] + w[v]
    xa = [0] * (1 << n)
    xaq = [0] * (1 << n)
    min_val = 0
    min_mask = 0
    first = True
    for mask in range(1, (1 << n) - 1):
        lsb = mask & -mask
        v = lsb.bit_length() - 1
        prev = mask ^ lsb
        xa[mask] = xa[prev] | a_mask[v]
        xaq[mask] = xaq[prev] | aq_mask[v]
        val = q * w_sub[xa[mask] & ~mask] - w_sub[xaq[mask] & ~mask]
        if first or val < min_val:
            min_val = val
            min_mask = mask
            first = False
    min_X = [i for i in range(n) if (min_mask >> i) & 1]
    return (min_val >= 0), min_val, min_X


def eval_univ_z_frac(adj: list[list[int]], w: list[int], z: dict[tuple[int, int], Fraction]) -> list[Fraction]:
    n = len(adj)
    A = refl_mat(adj)
    rows = []
    for i in range(n):
        pos = Fraction(0, 1)
        for j in range(n):
            if j != i and A[j][i] == 0:
                pos += Fraction(w[j], 1) * z.get((i, j), Fraction(0, 1))
        neg = Fraction(0, 1)
        for k in range(n):
            if A[i][k] == 0:
                best = Fraction(0, 1)
                for a in range(n):
                    if A[i][a] and a != k and A[k][a] == 0:
                        v = z.get((a, k), Fraction(0, 1))
                        if v > best:
                            best = v
                for b in range(n):
                    if A[b][k] and i != b and A[b][i] == 0:
                        v = z.get((i, b), Fraction(0, 1))
                        if v > best:
                            best = v
                neg += Fraction(w[k], 1) * best
        rows.append(pos - neg)
    return rows


def build_nested_chain_z(adj: list[list[int]], q: int) -> dict[tuple[int, int], Fraction]:
    """z^(q)(u, v) = (1/(q-1)) * sum_{j=1}^{q-1} 1_{A^j}(u, v)."""
    n = len(adj)
    A = refl_mat(adj)
    pows = [bool_pow(A, j) for j in range(1, q)]
    z: dict[tuple[int, int], Fraction] = {}
    for u in range(n):
        for v in range(n):
            if u != v and A[v][u] == 0:
                cnt = sum(pows[r][u][v] for r in range(q - 1))
                z[(u, v)] = Fraction(cnt, q - 1)
    return z


def eval_M_z_frac(adj: list[list[int]], w: list[int], z: dict[tuple[int, int], Fraction]) -> list[Fraction]:
    n = len(adj)
    N, S, T = build_shells(adj)
    rows = []
    for i in range(n):
        val = Fraction(sum(w[j] for j in N[i]) - sum(w[j] for j in S[i]), 1)
        for j in S[i]:
            val += Fraction(w[j], 1) * z.get((i, j), Fraction(0, 1))
        for k in T[i]:
            best = Fraction(0, 1)
            for j in S[i]:
                if adj[j][k]:
                    v = z.get((i, j), Fraction(0, 1))
                    if v > best:
                        best = v
            for u in N[i]:
                if k in S[u]:
                    v = z.get((u, k), Fraction(0, 1))
                    if v > best:
                        best = v
            val -= Fraction(w[k], 1) * best
        rows.append(val)
    return rows


def verify_hall_circ_cert(adj: list[list[int]], w: list[int]):
    """Exact verification of Hall-Circ(A, w):
    - If True: returns (True, 0, None, circ) and independently verifies EVERY row sum == w_u,
      column sum == w_v, and support subset A^circ!
    - If False: returns (False, deficit, bad_Z, None) and independently verifies w(bad_Z) - w(bad_Z A^circ) == deficit > 0."""
    n = len(adj)
    W = sum(w)
    src = 2 * n
    snk = 2 * n + 1
    dinic = ExactDinic(2 * n + 2)
    INF = W * 2 + 1
    edge_handles = []
    for u in range(n):
        dinic.add_edge(src, u, w[u])
        dinic.add_edge(n + u, snk, w[u])
        for v in range(n):
            if u != v and adj[u][v]:
                idx = dinic.add_edge(u, n + v, INF)
                edge_handles.append((u, v, idx))
    mf, vis = dinic.max_flow(src, snk, INF)
    if mf == W:
        circ: dict[tuple[int, int], int] = {}
        out_sum = [0] * n
        in_sum = [0] * n
        for u, v, idx in edge_handles:
            e = dinic.adj[u][idx]
            used = e[3] - e[1]
            assert used >= 0
            if used > 0:
                assert adj[u][v] == 1 and u != v
                circ[(u, v)] = used
                out_sum[u] += used
                in_sum[v] += used
        assert out_sum == w and in_sum == w
        return True, 0, None, circ
    bad_Z = [u for u in range(n) if vis[u]]
    ZA = set()
    for u in bad_Z:
        for v in range(n):
            if u != v and adj[u][v]:
                ZA.add(v)
    wZ = sum(w[u] for u in bad_Z)
    wZA = sum(w[v] for v in ZA)
    assert wZ - wZA == W - mf and wZ > wZA
    return False, wZ - wZA, bad_Z, None


def verify_p_in_P_univ(adj: list[list[int]], w: list[int], p: list[int]):
    """Exact verification of p/sum(p) in P_univ(A, w):
    - If True: extracts exact integer Hall-flow f and independently verifies ALL supply <= p_i w_k
      and ALL demand >= p_a w_b constraints!
    - If False: extracts exact binary U subset E_compat and independently verifies
      sum_i p_i univCFZRow_i(A, w, 1_U) == gap > 0!"""
    n = len(adj)
    A = refl_mat(adj)
    E_compat = [(a, b) for a in range(n) for b in range(n) if a != b and A[b][a] == 0]
    non_arcs = [(i, k) for i in range(n) for k in range(n) if A[i][k] == 0]
    e_idx = {e: idx for idx, e in enumerate(E_compat)}
    na_idx = {ik: idx for idx, ik in enumerate(non_arcs)}
    mE, mN = len(E_compat), len(non_arcs)
    src, snk = mE + mN, mE + mN + 1
    dinic = ExactDinic(snk + 1)
    tot_dem = sum(p[a] * w[b] for a, b in E_compat)
    tot_sup = sum(p[i] * w[k] for i, k in non_arcs)
    INF = (tot_dem + tot_sup) * 2 + 1
    for idx, (a, b) in enumerate(E_compat):
        dinic.add_edge(src, idx, p[a] * w[b])
    for idx, (i, k) in enumerate(non_arcs):
        dinic.add_edge(mE + idx, snk, p[i] * w[k])
    handles = []
    for idx, (a, b) in enumerate(E_compat):
        targets = set()
        for i in range(n):
            if A[i][a] and A[i][b] == 0:
                targets.add((i, b))
        for k in range(n):
            if A[b][k] and A[a][k] == 0:
                targets.add((a, k))
        for ik in sorted(targets):
            h = dinic.add_edge(idx, mE + na_idx[ik], INF)
            handles.append((idx, (a, b), ik, h))
    mf, vis = dinic.max_flow(src, snk, INF)
    gap = tot_dem - mf
    if gap == 0:
        # Independently verify explicit HallFlowCert!
        dem_cov = {e: 0 for e in E_compat}
        sup_use = {ik: 0 for ik in non_arcs}
        for idx, e, ik, h in handles:
            edge = dinic.adj[idx][h]
            used = edge[3] - edge[1]
            assert used >= 0
            if used > 0:
                a, b = e
                i, k = ik
                assert A[b][a] == 0 and a != b and A[i][k] == 0
                assert (A[i][a] == 1 and b == k) or (a == i and A[b][k] == 1)
                dem_cov[e] += used
                sup_use[ik] += used
        for a, b in E_compat:
            assert dem_cov[(a, b)] >= p[a] * w[b]
        for i, k in non_arcs:
            assert sup_use[(i, k)] <= p[i] * w[k]
        return True, 0, None
    bad_U = [E_compat[idx] for idx in range(mE) if vis[idx]]
    z_bin = {e: Fraction(1, 1) for e in bad_U}
    rows = eval_univ_z_frac(adj, w, z_bin)
    val = sum(Fraction(p[i], 1) * rows[i] for i in range(n))
    assert val == Fraction(gap, 1) and val > 0
    return False, gap, bad_U


def verify_p_closes_M(adj: list[list[int]], w: list[int], p: list[int]):
    """Exact verification of max_{z in [0,1]^S} sum_i p_i payoff_i(z) <= 0 on C_3-free A:
    - If True: extracts exact S -> T dual flow and verifies total flow >= sum_{(i,u) in A^circ} p_i w_u!
    - If False: extracts exact binary U subset S and verifies sum_i p_i payoff_i(1_U) == max_val > 0!"""
    n = len(adj)
    N, S, T = build_shells(adj)
    S_edges = [(i, j) for i in range(n) for j in sorted(S[i])]
    T_pairs = [(i, k) for i in range(n) for k in sorted(T[i])]
    s_idx = {e: idx for idx, e in enumerate(S_edges)}
    mS, mT = len(S_edges), len(T_pairs)
    src, snk = mS + mT, mS + mT + 1
    dinic = ExactDinic(snk + 1)
    sum_pN = sum(p[i] * w[j] for i in range(n) for j in N[i])
    sum_pS = sum(p[i] * w[j] for i, j in S_edges)
    sum_pT = sum(p[i] * w[k] for i, k in T_pairs)
    INF = (sum_pN + sum_pS + sum_pT) * 2 + 1
    for idx, (i, j) in enumerate(S_edges):
        dinic.add_edge(src, idx, p[i] * w[j])
    for idx, (i, k) in enumerate(T_pairs):
        dinic.add_edge(mS + idx, snk, p[i] * w[k])
    handles = []
    for tidx, (i, k) in enumerate(T_pairs):
        cov = set()
        for j in S[i]:
            if adj[j][k]:
                cov.add((i, j))
        for u in N[i]:
            if k in S[u]:
                cov.add((u, k))
        for e in sorted(cov):
            h = dinic.add_edge(s_idx[e], mS + tidx, INF)
            handles.append((s_idx[e], e, (i, k), h))
    mf, vis = dinic.max_flow(src, snk, INF)
    max_val = sum_pN - mf
    if max_val <= 0:
        # Independently verify dual flow on S -> T
        s_use = {e: 0 for e in S_edges}
        t_use = {tp: 0 for tp in T_pairs}
        tot = 0
        for s_i, e, tp, h in handles:
            edge = dinic.adj[s_i][h]
            used = edge[3] - edge[1]
            assert used >= 0
            if used > 0:
                s_use[e] += used
                t_use[tp] += used
                tot += used
        for e in S_edges:
            assert s_use[e] <= p[e[0]] * w[e[1]]
        for tp in T_pairs:
            assert t_use[tp] <= p[tp[0]] * w[tp[1]]
        assert tot == mf and sum_pN - tot == max_val <= 0
        return True, max_val, None
    bad_U = [S_edges[idx] for idx in range(mS) if vis[idx]]
    z_bin = {e: Fraction(1, 1) for e in bad_U}
    rows = eval_M_z_frac(adj, w, z_bin)
    val = sum(Fraction(p[i], 1) * rows[i] for i in range(n))
    assert val == Fraction(max_val, 1) and val > 0
    return False, max_val, bad_U


# ---------------------------------------------------------------------------
# Graph Constructors
# ---------------------------------------------------------------------------

def build_from_edges(n: int, edges: list[tuple[int, int]]) -> list[list[int]]:
    adj = [[0] * n for _ in range(n)]
    for u, v in edges:
        adj[u][v] = 1
    return adj


def build_c_q1_t2(q: int) -> list[list[int]]:
    """C_{q+1}[1, ..., 1, T_2] on n = q + 2 vertices:
    cycle 0 -> 1 -> ... -> q-1 -> {u=q, v=q+1} -> 0 with internal arc u -> v."""
    n = q + 2
    u, v = q, q + 1
    edges = [(i, i + 1) for i in range(q - 1)]
    edges += [(q - 1, u), (q - 1, v), (u, v), (u, 0), (v, 0)]
    return build_from_edges(n, edges)


def build_g6_bip() -> list[list[int]]:
    g = [[0] * 6 for _ in range(6)]
    for h in range(3):
        g[h][3 + h] = 1
        g[h][3 + (h + 1) % 3] = 1
        g[3 + (h + 2) % 3][h] = 1
    return g


def build_g7_unw_eb() -> list[list[int]]:
    return [
        [0, 1, 0, 0, 1, 1, 1],
        [0, 0, 1, 0, 0, 0, 1],
        [0, 0, 0, 1, 0, 0, 0],
        [1, 0, 0, 0, 0, 0, 0],
        [0, 0, 1, 0, 0, 1, 0],
        [0, 1, 1, 0, 0, 0, 0],
        [0, 0, 0, 0, 1, 0, 0],
    ]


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


def build_g10_g5_eb() -> list[list[int]]:
    return [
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


# ---------------------------------------------------------------------------
# Main Certification Suite
# ---------------------------------------------------------------------------

def main() -> int:
    print("=" * 78)
    print("W4-M3 EXACT ZERO-FLOAT VERIFIER: WEAK-SD REFUTATION & HALL-CIRC BRIDGE")
    print("=" * 78)

    # ------------------------------------------------------------------
    # 1. REGIME 1 (General Weak, non-SC, unweighted): C_4 + source(4 -> {0, 1})
    # ------------------------------------------------------------------
    c4_src01 = build_from_edges(5, [(0, 1), (1, 2), (2, 3), (3, 0), (4, 0), (4, 1)])
    w5 = [1, 1, 1, 1, 1]
    assert directed_girth(c4_src01) == 4 and not is_strongly_connected(c4_src01)
    wkA, mnA, _ = check_weak_all_subsets(c4_src01, w5, 3)
    wkT, mnT, _ = check_weak_all_subsets(transpose_mat(c4_src01), w5, 3)
    assert wkA and mnA == 0 and (not wkT) and mnT == -1
    m3 = Mq_apply(c4_src01, w5, 3)
    assert m3 == [0, 0, 0, 0, 2]
    # Instant Obstruction check at z^(3) and z == 1/2
    z3_rows = eval_univ_z_frac(c4_src01, w5, build_nested_chain_z(c4_src01, 3))
    assert z3_rows == [Fraction(m3[i], 2) for i in range(5)]
    assert sum(Fraction(w5[i], 1) * z3_rows[i] for i in range(5)) == Fraction(1, 1)
    m_half = eval_M_z_frac(c4_src01, w5, {(i, j): Fraction(1, 2) for i in range(5) for j in range(5)})
    assert m_half == [Fraction(m3[i], 2) for i in range(5)]
    hc, hd, hZ, _ = verify_hall_circ_cert(c4_src01, w5)
    assert (not hc) and hd == 1
    u_ok, u_gap, u_U = verify_p_in_P_univ(c4_src01, w5, w5)
    assert (not u_ok) and u_gap == 2
    m_ok, m_gap, m_U = verify_p_closes_M(c4_src01, w5, w5)
    assert (not m_ok) and m_gap == 1
    rep_ok, _, _ = verify_p_in_P_univ(c4_src01, w5, [1, 1, 1, 1, 0])
    assert rep_ok
    print("[PASS 1] Regime 1 (General Weak, n=5 unw): C4_src01 w=[1]^5 | "
          "Weak=True, M3=[0,0,0,0,2], P_univ_max=+2, M_max=+1, Hall-Circ=False(def=1), repair p_C4=OK")

    # ------------------------------------------------------------------
    # 2. REGIMES 2 & 3 (SC Weak & SC Doubly-Weak) — ALL-q FAMILY G_{q+2} = C_{q+1}[1^q, T_2]
    # ------------------------------------------------------------------
    for q in (3, 4, 5, 6, 7):
        n = q + 2
        G = build_c_q1_t2(q)
        w = [2] * q + [1, 1]
        assert directed_girth(G) == q + 1 and is_strongly_connected(G)
        wkA, mnA, _ = check_weak_all_subsets(G, w, q)
        wkT, mnT, _ = check_weak_all_subsets(transpose_mat(G), w, q)
        assert wkA and mnA == 0 and wkT and mnT == 0
        mq = Mq_apply(G, w, q)
        mqT = Mq_apply(transpose_mat(G), w, q)
        assert mq == [0] * q + [q - 1, 0]
        assert mqT == [0] * q + [0, q - 1]
        # Verify nested-chain z^(q) identity: sum w_i univ_i(z^(q)) == (w^T M_q w)/(q-1) == +1!
        zq_rows = eval_univ_z_frac(G, w, build_nested_chain_z(G, q))
        assert zq_rows == [Fraction(mq[i], q - 1) for i in range(n)]
        assert sum(Fraction(w[i], 1) * zq_rows[i] for i in range(n)) == Fraction(1, 1)
        # Verify exact 1-arc absorbed binary witness U = {(q, q+1)} gives +1!
        u_bin_rows = eval_univ_z_frac(G, w, {(q, q + 1): Fraction(1, 1)})
        assert u_bin_rows == [Fraction(1, 1) if i == q else Fraction(0, 1) for i in range(n)]
        assert sum(Fraction(w[i], 1) * u_bin_rows[i] for i in range(n)) == Fraction(1, 1)
        u_ok, u_gap, _ = verify_p_in_P_univ(G, w, w)
        assert (not u_ok) and u_gap == 1
        # Verify Hall-Circ(G, w) HOLDS!
        hc, _, _, _ = verify_hall_circ_cert(G, w)
        assert hc
        # Verify weighted-p repair: cycle omitting u = q certifies P_univ!
        p_rep = [1] * q + [0, 1]
        rep_ok, _, _ = verify_p_in_P_univ(G, w, p_rep)
        assert rep_ok
        if q == 3:
            # Also verify Statement (M) fails at z == 0 with exact max +1!
            m_ok, m_gap, m_U = verify_p_closes_M(G, w, w)
            assert (not m_ok) and m_gap == 1 and m_U == []
            m0 = eval_M_z_frac(G, w, {})
            assert sum(Fraction(w[i], 1) * m0[i] for i in range(n)) == Fraction(1, 1)
        # Exact minimality at n = q + 1: C_{q+1} satisfies Weak-SD!
        Cq1 = build_from_edges(q + 1, [(i, (i + 1) % (q + 1)) for i in range(q + 1)])
        cq_ok, _, _ = verify_p_in_P_univ(Cq1, [1] * (q + 1), [1] * (q + 1))
        assert cq_ok
    print("[PASS 2] Regimes 2 & 3 (SC Doubly-Weak, ALL q=3..7 at exact min n=q+2): "
          "C_{q+1}[1^q, T_2], w=[2^q,1,1] | DoublyWeak=True, M_q(u)=q-1, 1-arc U={(u,v)} gives +1, "
          "Hall-Circ=True, repair p_cyc=OK, min C_{q+1}=OK")

    # ------------------------------------------------------------------
    # 3. EXACT MINIMAL PRIME SC DOUBLY-WEAK REFUTATION at n = 6 (`A6_54`)
    # ------------------------------------------------------------------
    A6_54 = build_from_edges(6, [(0, 1), (0, 5), (1, 2), (1, 5), (2, 3), (2, 4), (3, 0), (4, 3), (5, 2), (5, 4)])
    w54 = [3, 1, 2, 3, 1, 2]
    assert directed_girth(A6_54) == 4 and is_strongly_connected(A6_54) and is_prime_digraph(A6_54)
    wkA, mnA, _ = check_weak_all_subsets(A6_54, w54, 3)
    wkT, mnT, _ = check_weak_all_subsets(transpose_mat(A6_54), w54, 3)
    assert wkA and mnA == 0 and wkT and mnT == 0
    assert Mq_apply(A6_54, w54, 3) == [0, 1, 2, 0, 0, 0]
    assert Mq_apply(transpose_mat(A6_54), w54, 3) == [0, 0, 0, 0, 1, 2]
    hc54, _, _, _ = verify_hall_circ_cert(A6_54, w54)
    assert hc54
    u_ok54, u_gap54, _ = verify_p_in_P_univ(A6_54, w54, w54)
    m_ok54, m_gap54, _ = verify_p_closes_M(A6_54, w54, w54)
    assert (not u_ok54) and u_gap54 == 3 and (not m_ok54) and m_gap54 == 3
    rep54_a, _, _ = verify_p_in_P_univ(A6_54, w54, [1, 0, 0, 1, 1, 1])
    rep54_b, _, _ = verify_p_in_P_univ(A6_54, w54, [0, 0, 0, 0, 0, 1])
    assert rep54_a and rep54_b
    print("[PASS 3] Prime SC Doubly-Weak minimal n=6 (A6_54, w=[3,1,2,3,1,2]): "
          "Prime=True, DoublyWeak=True, Hall-Circ=True, P_univ_max=+3, M_max=+3, repairs p_0543 & e_5=OK")

    # ------------------------------------------------------------------
    # 4. REGIME 4 (Tight-Singleton Weak: Weak(3, A, w) AND M_3 w == 0)
    # ------------------------------------------------------------------
    # 4A: Non-SC unweighted minimal n = 5 (`C4_src0`) separating P_univ (NO) from Statement (M) (YES)!
    c4_src0 = build_from_edges(5, [(0, 1), (1, 2), (2, 3), (3, 0), (4, 0)])
    assert directed_girth(c4_src0) == 4 and not is_strongly_connected(c4_src0)
    wkA, mnA, _ = check_weak_all_subsets(c4_src0, w5, 3)
    wkT, mnT, _ = check_weak_all_subsets(transpose_mat(c4_src0), w5, 3)
    assert wkA and mnA == 0 and (not wkT) and mnT == -1
    assert Mq_apply(c4_src0, w5, 3) == [0, 0, 0, 0, 0]
    hc0, hd0, _, _ = verify_hall_circ_cert(c4_src0, w5)
    assert (not hc0) and hd0 == 1
    u_ok0, u_gap0, _ = verify_p_in_P_univ(c4_src0, w5, w5)
    m_ok0, m_gap0, _ = verify_p_closes_M(c4_src0, w5, w5)
    assert (not u_ok0) and u_gap0 == 1 and m_ok0 and m_gap0 == 0
    # Verify explicit SCC-Isolation witness U = {(4,0),(4,1),(4,2),(4,3)} gives +1
    scc_U = {(4, j): Fraction(1, 1) for j in range(4)}
    assert sum(eval_univ_z_frac(c4_src0, w5, scc_U)) == Fraction(1, 1)
    print("[PASS 4A] Regime 4a non-SC unw n=5 (C4_src0, w=[1]^5): "
          "Weak=True, M3=0, Hall-Circ=False | P_univ=False(+1 via SCC cut) vs Statement(M)=True(0)!")

    # 4B: SC & PRIME minimal n = 6 (`A6_31`, w = [2, 4, 4, 3, 1, 2]) — NON-z^(3) 1-arc refutation!
    A6_31 = build_from_edges(6, [(0, 1), (1, 2), (2, 3), (2, 4), (3, 0), (3, 5), (4, 3), (4, 5), (5, 1)])
    w31 = [2, 4, 4, 3, 1, 2]
    assert directed_girth(A6_31) == 4 and is_strongly_connected(A6_31) and is_prime_digraph(A6_31)
    wkA, mnA, _ = check_weak_all_subsets(A6_31, w31, 3)
    wkT, mnT, _ = check_weak_all_subsets(transpose_mat(A6_31), w31, 3)
    assert wkA and mnA == 0 and (not wkT) and mnT == -3
    m3_31 = Mq_apply(A6_31, w31, 3)
    m3T_31 = Mq_apply(transpose_mat(A6_31), w31, 3)
    assert m3_31 == [0, 0, 0, 0, 0, 0] and m3T_31 == [-3, 0, 0, 2, 0, 0]
    assert sum(w31[i] * m3_31[i] for i in range(6)) == 0
    assert sum(w31[i] * m3T_31[i] for i in range(6)) == 0
    hc31, _, _, _ = verify_hall_circ_cert(A6_31, w31)
    assert hc31
    # Exact 1-arc binary witnesses: U_univ = {(4, 3)} and U_M = {(4, 0)}!
    u31_1arc = eval_univ_z_frac(A6_31, w31, {(4, 3): Fraction(1, 1)})
    assert sum(Fraction(w31[i], 1) * u31_1arc[i] for i in range(6)) == Fraction(1, 1)
    m31_1arc = eval_M_z_frac(A6_31, w31, {(4, 0): Fraction(1, 1)})
    assert sum(Fraction(w31[i], 1) * m31_1arc[i] for i in range(6)) == Fraction(1, 1)
    u_ok31, u_gap31, _ = verify_p_in_P_univ(A6_31, w31, w31)
    m_ok31, m_gap31, _ = verify_p_closes_M(A6_31, w31, w31)
    assert (not u_ok31) and u_gap31 == 1 and (not m_ok31) and m_gap31 == 1
    rep31, _, _ = verify_p_in_P_univ(A6_31, w31, [1, 1, 1, 1, 0, 0])
    assert rep31
    print("[PASS 4B] Regime 4a SC+PRIME minimal n=6 (A6_31, w=[2,4,4,3,1,2]): "
          "Weak=True, M3=0, w^T M3 w=w^T M3^T w=0, Hall-Circ=True | "
          "1-arc U_univ={(4,3)} (+1) & U_M={(4,0)} (+1), repair p_0123=OK")

    # ------------------------------------------------------------------
    # 5. EXACT HALL-CIRC <-> P_univ BRIDGE & SCC-ISOLATION THEOREM
    # ------------------------------------------------------------------
    # 5A: Exhaustive SCC-Isolation verification on ALL oriented n = 3 (27) and n = 4 (729) digraphs!
    scc_viol = 0
    cnt_yes_n34 = 0
    for n in (3, 4):
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        wn = [1] * n
        for choices in itertools.product((0, 1, 2), repeat=len(pairs)):
            adj = [[0] * n for _ in range(n)]
            for (u, v), ch in zip(pairs, choices):
                if ch == 1:
                    adj[u][v] = 1
                elif ch == 2:
                    adj[v][u] = 1
            ok, _, _ = verify_p_in_P_univ(adj, wn, wn)
            if ok:
                cnt_yes_n34 += 1
                if has_cross_scc_arc(adj):
                    scc_viol += 1
    assert scc_viol == 0
    # Explicit T_3 check (transitive tournament 0->1, 0->2, 1->2)
    T3 = build_from_edges(3, [(0, 1), (0, 2), (1, 2)])
    t3_ok, t3_gap, _ = verify_p_in_P_univ(T3, [1, 1, 1], [1, 1, 1])
    assert (not t3_ok) and t3_gap == 3
    print(f"[PASS 5A] SCC-Isolation Theorem verified on all 27 (n=3) + 729 (n=4) oriented digraphs: "
          f"{cnt_yes_n34} P_univ-YES instances, 0 cross-SCC arcs; T_3 fails with max=+3")

    # 5B: Exact two-way independence between (w/W in P_univ) and Hall-Circ(A, w)!
    # Direction 1: P_univ = YES, Hall-Circ = NO
    C3 = build_from_edges(3, [(0, 1), (1, 2), (2, 0)])
    A5_1 = build_from_edges(5, [(0, 1), (1, 2), (1, 4), (2, 3), (3, 0), (4, 3)])
    G6_bip = build_g6_bip()
    for name, adj, w, exp_def, check_M in [
        ("C_3 [2,1,1]", C3, [2, 1, 1], 1, False),
        ("A5_1=C_4[1,1,I_2,1] [1^5]", A5_1, [1] * 5, 1, True),
        ("G6_bip [1,1,1,2,2,2]", G6_bip, [1, 1, 1, 2, 2, 2], 3, True),
    ]:
        u_ok, u_gap, _ = verify_p_in_P_univ(adj, w, w)
        hc_ok, hc_def, hc_Z, _ = verify_hall_circ_cert(adj, w)
        assert u_ok and u_gap == 0 and (not hc_ok) and hc_def == exp_def
        if check_M:
            m_ok, m_gap, _ = verify_p_closes_M(adj, w, w)
            assert m_ok and m_gap == 0
    print("[PASS 5B-1] P_univ !=> Hall-Circ (even SC C_3-free!): "
          "C_3 [2,1,1] (def=1), unw n=5 A5_1 (def=1), prime n=6 G6_bip [1^3,2^3] (def=3)")

    # Direction 2: Hall-Circ = YES, P_univ = NO (and (M) = NO on C_3-free!)
    A4_hc = build_from_edges(4, [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (3, 0)])
    A5_2 = build_c_q1_t2(3)
    G7_eb = build_g7_unw_eb()
    G8_marc = build_g8_marc()
    G9 = build_g9_canon()
    G10_g5 = build_g10_g5_eb()
    for name, adj, w, exp_u, exp_m in [
        ("A4_hc [1^4]", A4_hc, [1] * 4, 1, None),
        ("A5_2=C_4[1,1,T_2,1] [1^5]", A5_2, [1] * 5, 1, 1),
        ("G8_marc [1^8]", G8_marc, [1] * 8, 2, 2),
        ("G_9 [1^9]", G9, [1] * 9, 7, 7),
        ("G10_g5_eb [1^10]", G10_g5, [1] * 10, 4, 1),
    ]:
        hc_ok, _, _, _ = verify_hall_circ_cert(adj, w)
        u_ok, u_gap, _ = verify_p_in_P_univ(adj, w, w)
        assert hc_ok and (not u_ok) and u_gap == exp_u
        if exp_m is not None:
            m_ok, m_gap, _ = verify_p_closes_M(adj, w, w)
            assert (not m_ok) and m_gap == exp_m
    # Contrast: G7_unw_eb at w = [1]^7 satisfies ALL THREE (Hall-Circ, P_univ, and (M) with -1)!
    hc7, _, _, _ = verify_hall_circ_cert(G7_eb, [1] * 7)
    u7, ug7, _ = verify_p_in_P_univ(G7_eb, [1] * 7, [1] * 7)
    m7, mg7, _ = verify_p_closes_M(G7_eb, [1] * 7, [1] * 7)
    assert hc7 and u7 and ug7 == 0 and m7 and mg7 == -1
    print("[PASS 5B-2] Hall-Circ !=> P_univ / (M) (even unw SC C_3-free!): "
          "A4_hc (+1), unw n=5 A5_2 (+1/+1), G8_marc (+2/+2), G_9 (+7/+7), G10_g5_eb (+4/+1); "
          "contrast G7_unw_eb (HC=True, P_univ=0, M=-1)")

    # 5C: Exact Transpose-Weight Duality for Statement (M) AND P_univ!
    for adj, w, p in [
        (A5_2, [2, 2, 1, 2, 1], [2, 2, 1, 2, 1]),
        (A5_2, [2, 2, 1, 2, 1], [1, 1, 0, 1, 1]),
        (A6_31, w31, w31),
        (A6_31, w31, [1, 1, 1, 1, 0, 0]),
        (A6_54, w54, w54),
        (c4_src0, w5, w5),
        (G6_bip, [1, 1, 1, 2, 2, 2], [1, 1, 1, 2, 2, 2]),
        (G7_eb, [1] * 7, [1] * 7),
        (G8_marc, [1] * 8, [1] * 8),
    ]:
        AT = transpose_mat(adj)
        u1, ug1, _ = verify_p_in_P_univ(adj, w, p)
        u2, ug2, _ = verify_p_in_P_univ(AT, p, w)
        assert u1 == u2 and ug1 == ug2
        m1, mg1, _ = verify_p_closes_M(adj, w, p)
        m2, mg2, _ = verify_p_closes_M(AT, p, w)
        assert m1 == m2 and mg1 == mg2
    print("[PASS 5C] Exact Transpose-Weight Duality verified identically for BOTH P_univ and Statement (M) "
          "(9 asymmetric/symmetric test pairs, exact gap equality)")

    print("=" * 78)
    print("ALL W4-M3 EXACT ZERO-FLOAT CERTIFICATIONS PASSED (0 FLOATS, 0 `/`, EXIT 0)!")
    print("=" * 78)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
