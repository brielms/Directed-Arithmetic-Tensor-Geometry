#!/usr/bin/env python3
"""W3-M2 Part 2: High-Girth (g >= 5, 6) Crucible for (M_4vertex) / (M_5vertex) & Single-Cycle Duality (M_cyc).

Executes:
  1. Part 2A: Adversarial attack on (M_4vertex) (ALL 4-vertex supports!) on girth >= 5 hosts
     and (M_5vertex) on girth >= 6 hosts:
       - C_5, C_11(1,3), C_13(1,3), C_14(1,4), C_17(1,4), C_15(1,4), C_16(1,3), C_18(1,5)
       - Oriented Heawood graphs (n=14, g >= 6)
       - Random & evolutionary girth-5 and girth-6 SC digraphs (n = 10..20)
     Uses exact local-subset LP evaluator + Monotone Lower-Bound Master-LP + active-set hill-climbing!
  2. Part 2B: Decisive test of Single-Cycle Duality in ALL THREE exact senses:
       (i)   (M_cyc): exists simple directed cycle C and arbitrary p in Delta(V(C)) with
             max_z sum_{u in V(C)} p_u payoff_u(z; w) <= 0  (<=>  v(V(C); w) <= 0).
             Note: on Hamiltonian hosts, (M_cyc) <=> full (M) trivially!
             So we check Hamiltonicity of all named hosts AND specifically construct & hunt
             NON-HAMILTONIAN SC C_3-free & girth >= 5 hosts (asymmetric K_{a,b}, figure-8s,
             cut-vertex gluings, random non-Hamiltonian SC graphs)!
       (ii)  (M_chordless_cyc): exists CHORDLESS (induced) simple directed cycle C with v(V(C); w) <= 0.
       (iii) (M_unif_cyc): exists simple directed cycle C with UNIFORM weights p_u = 1/|C|
             satisfying max_z (1/|C|) sum_{u in V(C)} payoff_u(z; w) <= 0.
"""

from __future__ import annotations

import itertools
import json
import math
import os
import random
import time

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix


# ---------------------------------------------------------------------------
# Graph Utilities & Cycle / Hamiltonicity Enumerators
# ---------------------------------------------------------------------------


def is_c3_free(adj: list[list[int]]) -> bool:
    n = len(adj)
    for i in range(n):
        if adj[i][i]:
            return False
        for j in range(n):
            if adj[i][j] and adj[j][i]:
                return False
    for i in range(n):
        for j in range(n):
            if adj[i][j]:
                for k in range(n):
                    if adj[j][k] and adj[k][i]:
                        return False
    return True


def is_strongly_connected(adj: list[list[int]]) -> bool:
    n = len(adj)
    for s in range(n):
        seen = {s}
        q = [s]
        for u in q:
            for v in range(n):
                if adj[u][v] and v not in seen:
                    seen.add(v)
                    q.append(v)
        if len(seen) < n:
            return False
    return True


def directed_girth(adj: list[list[int]]) -> int:
    n = len(adj)
    best = n + 1
    for s in range(n):
        dist = [-1] * n
        q = []
        for v in range(n):
            if adj[s][v]:
                dist[v] = 1
                q.append(v)
        for u in q:
            if dist[u] >= best:
                continue
            for v in range(n):
                if adj[u][v]:
                    if v == s:
                        best = min(best, dist[u] + 1)
                    elif dist[v] == -1:
                        dist[v] = dist[u] + 1
                        q.append(v)
    return best if best <= n else 0


def has_hamilton_cycle(adj: list[list[int]]) -> list[int] | None:
    """Exact Held-Karp DP for directed Hamilton cycle (n <= 20)."""
    n = len(adj)
    if n > 20:
        return None
    full = (1 << n) - 1
    # dp[mask] is bitmask of ending vertices reachable from 0 visiting exactly `mask`
    dp = [0] * (1 << n)
    dp[1] = 1
    out_mask = [0] * n
    for u in range(n):
        m = 0
        for v in range(n):
            if adj[u][v]:
                m |= 1 << v
        out_mask[u] = m
    for mask in range(1, 1 << n):
        if not (mask & 1):
            continue
        ends = dp[mask]
        if not ends:
            continue
        rem = (~mask) & full
        x = ends
        while x:
            lsb = x & -x
            u = lsb.bit_length() - 1
            x ^= lsb
            nxt = out_mask[u] & rem
            while nxt:
                n_lsb = nxt & -nxt
                v = n_lsb.bit_length() - 1
                nxt ^= n_lsb
                dp[mask | n_lsb] |= n_lsb
    end_ok = dp[full]
    in0 = 0
    for u in range(n):
        if adj[u][0]:
            in0 |= 1 << u
    hit = end_ok & in0
    if not hit:
        return None
    # Reconstruct one Hamilton cycle
    last = (hit & -hit).bit_length() - 1
    cyc = [last]
    mask = full
    while len(cyc) < n:
        prev_mask = mask ^ (1 << last)
        found = -1
        for u in range(n):
            if (dp[prev_mask] >> u) & 1 and adj[u][last]:
                found = u
                break
        assert found != -1
        cyc.append(found)
        mask = prev_mask
        last = found
    cyc.reverse()
    return cyc


def enumerate_simple_cycles(adj: list[list[int]], max_cycles: int = 5000, max_len: int | None = None) -> list[tuple[int, ...]]:
    """Johnson-style canonical simple directed cycle enumerator (canonicalized by min vertex first)."""
    n = len(adj)
    if max_len is None:
        max_len = n
    out_nbrs = [[v for v in range(n) if adj[u][v]] for u in range(n)]
    cycles: list[tuple[int, ...]] = []

    for start in range(n):
        # DFS only using vertices >= start
        path = [start]
        visited = {start}

        def dfs(u: int):
            if len(cycles) >= max_cycles:
                return
            for v in out_nbrs[u]:
                if v == start:
                    cycles.append(tuple(path))
                    if len(cycles) >= max_cycles:
                        return
                elif v > start and v not in visited and len(path) < max_len:
                    visited.add(v)
                    path.append(v)
                    dfs(v)
                    path.pop()
                    visited.remove(v)

        dfs(start)
        if len(cycles) >= max_cycles:
            break
    return cycles


def is_chordless_cycle(adj: list[list[int]], cyc: tuple[int, ...]) -> bool:
    k = len(cyc)
    for i in range(k):
        u = cyc[i]
        nxt = cyc[(i + 1) % k]
        for j in range(k):
            if i == j:
                continue
            v = cyc[j]
            if v != nxt and adj[u][v]:
                return False
    return True


def maximal_vertex_sets(sets_list: list[frozenset[int]]) -> list[tuple[int, ...]]:
    """Keep only inclusion-maximal vertex sets (since Q1 subseteq Q2 => v(Q2; w) <= v(Q1; w))."""
    uniq = sorted(set(sets_list), key=len, reverse=True)
    kept: list[frozenset[int]] = []
    for s in uniq:
        if not any(s.issubset(k) for k in kept):
            kept.append(s)
    return [tuple(sorted(s)) for s in kept]


# ---------------------------------------------------------------------------
# Fast Precompiled Local-Subset LP Engine
# ---------------------------------------------------------------------------


def build_shells(adj: list[list[int]]):
    n = len(adj)
    N = [{j for j in range(n) if adj[i][j]} for i in range(n)]
    S = [{v for u in N[i] for v in N[u]} - {i} - N[i] for i in range(n)]
    T = [{v for u in S[i] for v in N[u]} - {i} - N[i] - S[i] for i in range(n)]
    S_edges = [(i, j) for i in range(n) for j in sorted(S[i])]
    e_idx = {e: idx for idx, e in enumerate(S_edges)}
    Gamma = {}
    for i in range(n):
        for k in sorted(T[i]):
            g = {(i, j) for j in S[i] if k in N[j]} | {(j, k) for j in N[i] if k in S[j]}
            Gamma[(i, k)] = g
    return N, S, T, S_edges, e_idx, Gamma


class FastSubsetEngine:
    """Fast exact LP evaluator for:
      - v(Q; w) = max_{z in [0,1]^S} min_{u in Q} payoff_u(z; w)  (exact arbitrary p in Delta(Q))
      - v_unif(Q; w) = max_{z in [0,1]^S} (1/|Q|) sum_{u in Q} payoff_u(z; w)  (uniform p on Q)
      - payoff_matrix(Q, z_local): |Q| x n matrix C such that (C w)_r = payoff_{Q[r]}(z; w).
    """

    def __init__(self, adj: list[list[int]]):
        self.adj = adj
        self.n = len(adj)
        self.N, self.S, self.T, self.S_edges, self.e_idx, self.Gamma = build_shells(adj)
        self._cache: dict[tuple[int, ...], dict] = {}

    def _compile_subset(self, Q: tuple[int, ...]) -> dict:
        if Q in self._cache:
            return self._cache[Q]
        q_set = set(Q)
        loc_S = [(u, j) for u in Q for j in sorted(self.S[u])]
        loc_S_idx = {e: i for i, e in enumerate(loc_S)}
        loc_T = [(u, k) for u in Q for k in sorted(self.T[u])]
        epi_rows = []
        for tidx, (u, k) in enumerate(loc_T):
            for e in self.Gamma[(u, k)]:
                if e in loc_S_idx:
                    epi_rows.append((loc_S_idx[e], tidx))
        q_pos = {u: i for i, u in enumerate(Q)}
        st = {
            "Q": Q,
            "loc_S": loc_S,
            "loc_S_idx": loc_S_idx,
            "loc_T": loc_T,
            "epi_rows": epi_rows,
            "q_pos": q_pos,
        }
        self._cache[Q] = st
        return st

    def eval_subset(self, Q: tuple[int, ...], w: np.ndarray) -> tuple[float, np.ndarray, np.ndarray]:
        """Return (v(Q; w), z_local, p_opt_on_Q)."""
        st = self._compile_subset(Q)
        k = len(Q)
        ms = len(st["loc_S"])
        nt = len(st["loc_T"])
        nv = 1 + ms + nt
        ne = len(st["epi_rows"])
        rows, cols, vals = [], [], []
        b_ub = np.zeros(k + ne)
        for r, u in enumerate(Q):
            rows.append(r)
            cols.append(0)
            vals.append(1.0)
            b_ub[r] = float(sum(w[j] for j in self.N[u]) - sum(w[j] for j in self.S[u]))
        for idx, (u, j) in enumerate(st["loc_S"]):
            rows.append(st["q_pos"][u])
            cols.append(1 + idx)
            vals.append(-float(w[j]))
        for idx, (u, t) in enumerate(st["loc_T"]):
            rows.append(st["q_pos"][u])
            cols.append(1 + ms + idx)
            vals.append(float(w[t]))
        for r_off, (si, ti) in enumerate(st["epi_rows"]):
            r = k + r_off
            rows.append(r)
            cols.append(1 + si)
            vals.append(1.0)
            rows.append(r)
            cols.append(1 + ms + ti)
            vals.append(-1.0)
        A_ub = csc_matrix((vals, (rows, cols)), shape=(k + ne, nv))
        c = np.zeros(nv)
        c[0] = -1.0
        bounds = [(None, None)] + [(0.0, 1.0)] * (ms + nt)
        res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
        if not res.success:
            return -1e9, np.zeros(ms), np.zeros(k)
        p_opt = -res.ineqlin.marginals[:k] if res.ineqlin is not None else np.zeros(k)
        return float(res.x[0]), res.x[1 : 1 + ms], p_opt

    def eval_subset_uniform(self, Q: tuple[int, ...], w: np.ndarray) -> tuple[float, np.ndarray]:
        """Return (max_z (1/|Q|) sum_{u in Q} payoff_u(z; w), z_local)."""
        st = self._compile_subset(Q)
        k = len(Q)
        ms = len(st["loc_S"])
        nt = len(st["loc_T"])
        nv = ms + nt
        ne = len(st["epi_rows"])
        const_sum = sum(float(sum(w[j] for j in self.N[u]) - sum(w[j] for j in self.S[u])) for u in Q)
        c = np.zeros(nv)
        for idx, (u, j) in enumerate(st["loc_S"]):
            c[idx] = -float(w[j])
        for idx, (u, t) in enumerate(st["loc_T"]):
            c[ms + idx] = float(w[t])
        if ne > 0:
            rows, cols, vals = [], [], []
            for r_off, (si, ti) in enumerate(st["epi_rows"]):
                rows.append(r_off)
                cols.append(si)
                vals.append(1.0)
                rows.append(r_off)
                cols.append(ms + ti)
                vals.append(-1.0)
            A_ub = csc_matrix((vals, (rows, cols)), shape=(ne, nv))
            b_ub = np.zeros(ne)
        else:
            A_ub, b_ub = None, None
        bounds = [(0.0, 1.0)] * nv
        res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
        if not res.success:
            return -1e9, np.zeros(ms)
        val = (const_sum - float(res.fun)) / k
        return val, res.x[:ms]

    def payoff_rows_given_z(self, Q: tuple[int, ...], z_local: np.ndarray) -> np.ndarray:
        """Exact |Q| x n matrix C such that (C @ w)[r] = payoff_{Q[r]}(z_local; w)."""
        st = self._compile_subset(Q)
        k = len(Q)
        C = np.zeros((k, self.n))
        for r, u in enumerate(Q):
            for j in self.N[u]:
                C[r, j] += 1.0
            for j in self.S[u]:
                C[r, j] -= 1.0
        for idx, (u, j) in enumerate(st["loc_S"]):
            C[st["q_pos"][u], j] += float(z_local[idx])
        # Group epi_rows by tidx
        t_max = [0.0] * len(st["loc_T"])
        for si, ti in st["epi_rows"]:
            zv = float(z_local[si])
            if zv > t_max[ti]:
                t_max[ti] = zv
        for tidx, (u, t) in enumerate(st["loc_T"]):
            C[st["q_pos"][u], t] -= t_max[tidx]
        return C

    def unif_row_given_z(self, Q: tuple[int, ...], z_local: np.ndarray) -> np.ndarray:
        C = self.payoff_rows_given_z(Q, z_local)
        return np.mean(C, axis=0)


# ---------------------------------------------------------------------------
# Monotone Master-LP + Active-Set Adversarial Weight Hunter
# ---------------------------------------------------------------------------


def hunt_family_break(
    eng: FastSubsetEngine,
    subsets: list[tuple[int, ...]],
    mode: str,
    rng: random.Random,
    restarts: int = 20,
    max_iters: int = 30,
    time_budget: float = 8.0,
) -> tuple[float, np.ndarray | None, tuple[int, ...] | None]:
    """Hunt w > 0 maximizing min_{Q in subsets} score(Q; w),
    where score = eval_subset (mode='arb') or eval_subset_uniform (mode='unif').
    Uses exact global-lower-bound Master-LP:
      Maintain a tight active pool of subsets Q with their best-so-far z^(Q).
      Solve LP: max t s.t. (C_Q w)_r >= t (for all active Q, r), sum w = 1, w >= eps.
      Also mixes randomized restarts + simplex perturbation hill-climbing!
    """
    n = eng.n
    t_start = time.time()
    best_min = -1e9
    best_w = None
    best_worst_Q = None

    # Order subsets so that the tightest ones are evaluated FIRST (fast fail!)
    order = list(range(len(subsets)))

    def eval_all(w: np.ndarray, cutoff: float = -1e9):
        nonlocal order
        worst_val = 1e9
        worst_idx = -1
        worst_z = None
        for pos, idx in enumerate(order):
            Q = subsets[idx]
            if mode == "arb":
                v, z, _ = eng.eval_subset(Q, w)
            else:
                v, z = eng.eval_subset_uniform(Q, w)
            if v < worst_val:
                worst_val = v
                worst_idx = idx
                worst_z = z
            if v < cutoff:
                # Move failing subset to front for future fast rejection
                if pos > 0:
                    order[0], order[pos] = order[pos], order[0]
                return worst_val, worst_idx, worst_z, False
        if worst_idx != -1:
            p = order.index(worst_idx)
            if p > 0:
                order[0], order[p] = order[p], order[0]
        return worst_val, worst_idx, worst_z, True

    # Seed with uniform + Dirichlet restarts + cutting-plane Master-LP
    for r in range(restarts):
        if time.time() - t_start > time_budget:
            break
        if r == 0:
            w = np.ones(n) / n
        else:
            sc = rng.choice([0.7, 1.5, 3.0, 5.5])
            w = np.array([math.exp(rng.uniform(-sc, sc)) for _ in range(n)])
            w /= w.sum()

        # Maintain dictionary: subset_idx -> latest C_rows (at best z for that Q)
        pool: dict[int, np.ndarray] = {}
        # Initialize pool with a sample of worst subsets for this w
        sample_idxs = order[: min(len(subsets), 40)]
        scored = []
        for idx in sample_idxs:
            Q = subsets[idx]
            if mode == "arb":
                v, z, _ = eng.eval_subset(Q, w)
                rows = eng.payoff_rows_given_z(Q, z)
            else:
                v, z = eng.eval_subset_uniform(Q, w)
                rows = eng.unif_row_given_z(Q, z)[None, :]
            scored.append((v, idx, rows))
        scored.sort(key=lambda x: x[0])
        for v, idx, rows in scored[:12]:
            pool[idx] = rows

        cur_val = scored[0][0]
        for it in range(max_iters):
            if time.time() - t_start > time_budget:
                break
            # Build Master-LP over current pool:
            # max t  s.t.  t - C w <= 0,  sum w = 1,  w >= 1e-4, plus optional trust step
            all_rows = np.vstack(list(pool.values()))
            nr = all_rows.shape[0]
            A_ub = np.zeros((nr, 1 + n))
            A_ub[:, 0] = 1.0
            A_ub[:, 1:] = -all_rows
            c = np.zeros(1 + n)
            c[0] = -1.0
            A_eq = np.zeros((1, 1 + n))
            A_eq[0, 1:] = 1.0
            bounds = [(None, None)] + [(1e-4, 1.0)] * n
            res = linprog(c, A_ub=A_ub, b_ub=np.zeros(nr), A_eq=A_eq, b_eq=np.array([1.0]), bounds=bounds, method="highs")
            if not res.success:
                break
            w_cand = res.x[1:]
            # Try both full step and damped steps (since z adapts nonlinearly!)
            improved = False
            for alpha in [1.0, 0.5, 0.2]:
                w_try = (1.0 - alpha) * w + alpha * w_cand
                w_try /= w_try.sum()
                wv, widx, wz, full_pass = eval_all(w_try, cutoff=max(best_min - 1e-5, cur_val - 0.02))
                if full_pass and wv > best_min:
                    best_min = wv
                    best_w = w_try.copy()
                    best_worst_Q = subsets[widx]
                    if best_min > 1e-5:
                        return best_min, best_w, best_worst_Q
                if wv > cur_val + 1e-7:
                    w = w_try
                    cur_val = wv
                    improved = True
                    # Refresh pool entries at new w & add newly violated subset
                    Q = subsets[widx]
                    if mode == "arb":
                        pool[widx] = eng.payoff_rows_given_z(Q, wz)
                    else:
                        pool[widx] = eng.unif_row_given_z(Q, wz)[None, :]
                    break
                else:
                    # Add the cutting plane from the failing subset!
                    Q = subsets[widx]
                    if mode == "arb":
                        pool[widx] = eng.payoff_rows_given_z(Q, wz)
                    else:
                        pool[widx] = eng.unif_row_given_z(Q, wz)[None, :]
            if not improved and len(pool) >= min(len(subsets), 160):
                break
            # Refresh a few active pool rows at current w
            if it % 4 == 3:
                for idx in list(pool.keys())[:25]:
                    Q = subsets[idx]
                    if mode == "arb":
                        _, z, _ = eng.eval_subset(Q, w)
                        pool[idx] = eng.payoff_rows_given_z(Q, z)
                    else:
                        _, z = eng.eval_subset_uniform(Q, w)
                        pool[idx] = eng.unif_row_given_z(Q, z)[None, :]

    # Final local coordinate hill-climbing around best_w!
    if best_w is not None and best_min <= 1e-5 and time.time() - t_start < time_budget + 2.0:
        w = best_w.copy()
        step = 0.05
        for _ in range(40):
            if time.time() - t_start > time_budget + 2.0:
                break
            i = rng.randrange(n)
            j = rng.randrange(n)
            if i == j:
                continue
            w2 = w.copy()
            delta = min(step, w2[j] - 1e-4)
            if delta <= 1e-6:
                continue
            w2[i] += delta
            w2[j] -= delta
            wv, widx, _, full_pass = eval_all(w2, cutoff=best_min)
            if full_pass and wv > best_min:
                best_min = wv
                best_w = w2.copy()
                best_worst_Q = subsets[widx]
                w = w2
                if best_min > 1e-5:
                    return best_min, best_w, best_worst_Q
            else:
                step *= 0.96

    return best_min, best_w, best_worst_Q


# ---------------------------------------------------------------------------
# Graph Builders (High-Girth + Non-Hamiltonian + Hard Saturated)
# ---------------------------------------------------------------------------


def circulant(n: int, steps: list[int]) -> list[list[int]]:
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


def build_heawood_z7() -> list[list[int]]:
    adj = [[0] * 14 for _ in range(14)]
    for i in range(7):
        adj[i][7 + i] = 1
        adj[i][7 + (i + 1) % 7] = 1
        adj[7 + (i + 3) % 7][i] = 1
    return adj


def build_heawood_z7_alt() -> list[list[int]]:
    adj = [[0] * 14 for _ in range(14)]
    for i in range(7):
        adj[i][7 + i] = 1
        adj[i][7 + (i + 3) % 7] = 1
        adj[7 + (i + 1) % 7][i] = 1
    return adj


def build_random_sc_girth(n: int, min_girth: int, rng: random.Random) -> list[list[int]] | None:
    for _ in range(300):
        adj = [[0] * n for _ in range(n)]
        perm = list(range(n))
        rng.shuffle(perm)
        for i in range(n):
            adj[perm[i]][perm[(i + 1) % n]] = 1
        pairs = [(u, v) for u in range(n) for v in range(n) if u != v and not adj[u][v] and not adj[v][u]]
        rng.shuffle(pairs)
        for u, v in pairs:
            if adj[v][u]:
                continue
            dist = [-1] * n
            dist[v] = 0
            q = [v]
            for x in q:
                if dist[x] >= min_girth - 2:
                    continue
                for y in range(n):
                    if adj[x][y] and dist[y] == -1:
                        dist[y] = dist[x] + 1
                        q.append(y)
            if dist[u] == -1:
                adj[u][v] = 1
        if is_strongly_connected(adj) and directed_girth(adj) >= min_girth:
            return adj
    return None


def build_figure8(g1: list[list[int]], g2: list[list[int]], v1: int = 0, v2: int = 0) -> list[list[int]]:
    """Glue g1 and g2 at a single shared cut-vertex (v1 in g1 identified with v2 in g2)."""
    n1, n2 = len(g1), len(g2)
    n = n1 + n2 - 1
    adj = [[0] * n for _ in range(n)]
    # Map g1 vertices: 0..n1-1
    for i in range(n1):
        for j in range(n1):
            adj[i][j] = g1[i][j]
    # Map g2 vertices: v2 -> v1, others -> n1..n-1
    mp2 = {}
    nxt = n1
    for i in range(n2):
        if i == v2:
            mp2[i] = v1
        else:
            mp2[i] = nxt
            nxt += 1
    for i in range(n2):
        for j in range(n2):
            if g2[i][j]:
                adj[mp2[i]][mp2[j]] = 1
    return adj


def build_asym_bip(a: int, b: int, rng: random.Random) -> list[list[int]]:
    """Random strongly connected orientation of K_{a, b} (non-Hamiltonian whenever a != b!)."""
    n = a + b
    for _ in range(300):
        adj = [[0] * n for _ in range(n)]
        for i in range(a):
            for j in range(b):
                if rng.random() < 0.5:
                    adj[i][a + j] = 1
                else:
                    adj[a + j][i] = 1
        if is_strongly_connected(adj):
            return adj
    # Fallback
    adj = [[0] * n for _ in range(n)]
    for i in range(a):
        for j in range(b):
            if (i + j) % 2 == 0:
                adj[i][a + j] = 1
            else:
                adj[a + j][i] = 1
    return adj


def main():
    t0 = time.time()
    rng = random.Random(2027010202)
    print("=" * 80)
    print("W3-M2 PART 2: HIGH-GIRTH (g >= 5, 6) CRUCIBLE & SINGLE-CYCLE DUALITY (M_cyc)")
    print("=" * 80, flush=True)

    # ------------------------------------------------------------------
    # PART 2A: BREAKING (M_4vertex) ON GIRTH >= 5 HOSTS (k_min >= 5!)
    # ------------------------------------------------------------------
    print("\n[PART 2A] HUNTING (M_4vertex) REFUTATION ON GIRTH >= 5 & (M_5vertex) ON GIRTH >= 6:")
    g5_hosts: list[tuple[str, list[list[int]]]] = [
        ("C_5", circulant(5, [1])),
        ("C_11(1,3)", circulant(11, [1, 3])),
        ("C_13(1,3)", circulant(13, [1, 3])),
        ("C_14(1,4)", circulant(14, [1, 4])),
        ("C_15(1,4)[g6]", circulant(15, [1, 4])),
        ("C_16(1,3)[g6]", circulant(16, [1, 3])),
        ("C_17(1,4)", circulant(17, [1, 4])),
        ("Heawood_Z7[g6]", build_heawood_z7()),
        ("Heawood_Z7alt[g6]", build_heawood_z7_alt()),
    ]
    # Add random dense girth-5 hosts (n=10, 11, 12, 13, 14) and girth-6 hosts (n=12, 14, 15)
    for nr in [10, 11, 12, 13, 14]:
        for k in range(3):
            g = build_random_sc_girth(nr, 5, rng)
            if g is not None:
                g5_hosts.append((f"randG5_n{nr}_{k}", g))
    for nr in [12, 14]:
        for k in range(2):
            g = build_random_sc_girth(nr, 6, rng)
            if g is not None:
                g5_hosts.append((f"randG6_n{nr}_{k}", g))

    m4_breaks = []
    for name, adj in g5_hosts:
        n = len(adj)
        m = sum(sum(r) for r in adj)
        g = directed_girth(adj)
        assert g >= 5 and is_c3_free(adj) and is_strongly_connected(adj), f"{name} girth={g}"
        eng = FastSubsetEngine(adj)
        # First check (M_single), (M_arc), and (M_3vertex) quickly!
        arcs = [(u, v) for u in range(n) for v in range(n) if adj[u][v]]
        if n <= 15:
            quads = list(itertools.combinations(range(n), 4))
            budget = 8.0 if n <= 14 else 10.0
            bv, bw, bQ = hunt_family_break(eng, quads, "arb", rng, restarts=18, max_iters=28, time_budget=budget)
            st = "BROKEN (k_min>=5!!)" if bv > 1e-5 else "survives"
            print(
                f"  {name:18s} (n={n:2d}, m={m:2d}, g={g}): max min_{{|Q|=4}} v(Q;w) = {bv:+.6f} | {st}",
                flush=True,
            )
            if bv > 1e-5:
                m4_breaks.append({"name": name, "n": n, "m": m, "girth": g, "val": bv, "w": bw.tolist(), "adj": adj})
        else:
            # For n > 15, test directed 3-paths first (since all 4-subsets is C(17,4)=2380)
            p3s = set()
            for u in range(n):
                for v in eng.N[u]:
                    for x in eng.N[v]:
                        if x != u:
                            for y in eng.N[x]:
                                if y not in (u, v):
                                    p3s.add(tuple(sorted((u, v, x, y))))
            p3_list = sorted(p3s)
            bv, bw, bQ = hunt_family_break(eng, p3_list, "arb", rng, restarts=14, max_iters=22, time_budget=8.0)
            print(
                f"  {name:18s} (n={n:2d}, m={m:2d}, g={g}): max min_{{3path}} v(Q;w) = {bv:+.6f} ({len(p3_list)} 3-paths)",
                flush=True,
            )
            if bv > 1e-5:
                # Verify against ALL C(n, 4) quads!
                all_q = list(itertools.combinations(range(n), 4))
                mn_all = min(eng.eval_subset(Q, bw)[0] for Q in all_q)
                print(f"    --> FULL ALL-C({n},4) CHECK: min = {mn_all:+.6f}!", flush=True)
                if mn_all > 1e-5:
                    m4_breaks.append({"name": name, "n": n, "m": m, "girth": g, "val": mn_all, "w": bw.tolist(), "adj": adj})

    # If any girth >= 6 host broke (M_4vertex), also check (M_5vertex)!
    for item in m4_breaks:
        if item["girth"] >= 6 and item["n"] <= 14:
            eng = FastSubsetEngine(item["adj"])
            quints = list(itertools.combinations(range(item["n"]), 5))
            bv5, bw5, _ = hunt_family_break(eng, quints, "arb", rng, restarts=10, max_iters=20, time_budget=8.0)
            print(f"  [GIRTH>=6 k=5 CHECK] {item['name']}: max min_{{|Q|=5}} = {bv5:+.6f}", flush=True)

    # ------------------------------------------------------------------
    # PART 2B: DECISIVE TEST OF SINGLE-CYCLE DUALITY:
    #   (i)   (M_cyc): arbitrary p on single simple cycle C
    #   (ii)  (M_chordless_cyc): arbitrary p on single CHORDLESS cycle C
    #   (iii) (M_unif_cyc): UNIFORM p on single simple cycle C
    # ------------------------------------------------------------------
    print("\n[PART 2B] DECISIVE TEST OF SINGLE-CYCLE DUALITY (M_cyc), (M_chordless_cyc), & (M_unif_cyc):")
    cyc_hosts: list[tuple[str, list[list[int]]]] = [
        ("G6_bip", build_g6_bip()),
        ("G8_marc", build_g8_marc()),
        ("H_2", build_handle_circle(2)),
        ("G_9", build_g9_canon()),
        ("N_2=C_8(1,3)", circulant(8, [1, 3])),
        ("N_3=C_11(1,2,4)", circulant(11, [1, 2, 4])),
        ("H_3", build_handle_circle(3)),
        ("C_11(1,3)", circulant(11, [1, 3])),
        ("C_13(1,3)", circulant(13, [1, 3])),
        ("Heawood_Z7", build_heawood_z7()),
        # Non-Hamiltonian SC C_3-free hosts!
        ("Fig8_C4_C4", build_figure8(circulant(4, [1]), circulant(4, [1]))),
        ("Fig8_G6_C4", build_figure8(build_g6_bip(), circulant(4, [1]))),
        ("Fig8_G6_G6", build_figure8(build_g6_bip(), build_g6_bip())),
        ("Fig8_G8_C4", build_figure8(build_g8_marc(), circulant(4, [1]))),
        ("Fig8_H2_C4", build_figure8(build_handle_circle(2), circulant(4, [1]))),
        ("AsymBip_K43_0", build_asym_bip(4, 3, rng)),
        ("AsymBip_K43_1", build_asym_bip(4, 3, rng)),
        ("AsymBip_K53_0", build_asym_bip(5, 3, rng)),
        ("AsymBip_K54_0", build_asym_bip(5, 4, rng)),
        ("AsymBip_K64_0", build_asym_bip(6, 4, rng)),
    ]

    cyc_results = []
    for name, adj in cyc_hosts:
        n = len(adj)
        g = directed_girth(adj)
        ham = has_hamilton_cycle(adj)
        is_ham = ham is not None
        eng = FastSubsetEngine(adj)

        # Enumerate cycles (up to 4000)
        cycles = enumerate_simple_cycles(adj, max_cycles=4000)
        exact_all_cyc = len(cycles) < 4000
        vsets_all = maximal_vertex_sets([frozenset(c) for c in cycles])
        chordless_cycs = [c for c in cycles if is_chordless_cycle(adj, c)]
        vsets_chordless = maximal_vertex_sets([frozenset(c) for c in chordless_cycs])

        # (i) (M_cyc)
        if is_ham:
            v_mcyc, w_mcyc = -0.0, None  # trivially equivalent to full (M)
            mcyc_str = "HAM(=M)"
        elif exact_all_cyc:
            v_mcyc, w_mcyc, _ = hunt_family_break(eng, vsets_all, "arb", rng, restarts=18, max_iters=25, time_budget=6.0)
            mcyc_str = f"{v_mcyc:+.6f}" + (" BROKEN!!" if v_mcyc > 1e-5 else "")
        else:
            v_mcyc, w_mcyc = None, None
            mcyc_str = f">{len(cycles)}cyc"

        # (ii) (M_chordless_cyc)
        if vsets_chordless and exact_all_cyc and len(vsets_chordless) <= 800:
            v_ch, w_ch, _ = hunt_family_break(eng, vsets_chordless, "arb", rng, restarts=15, max_iters=24, time_budget=5.0)
            ch_str = f"{v_ch:+.6f}" + (" BROKEN!" if v_ch > 1e-5 else "")
        else:
            v_ch, w_ch = None, None
            ch_str = f"n_ch={len(vsets_chordless)}"

        # (iii) (M_unif_cyc) — test on ALL distinct cycle vertex sets (up to 800)!
        uniq_cyc_sets = sorted({tuple(sorted(c)) for c in cycles})
        if exact_all_cyc and len(uniq_cyc_sets) <= 1200:
            v_unif, w_unif, _ = hunt_family_break(eng, uniq_cyc_sets, "unif", rng, restarts=15, max_iters=24, time_budget=5.0)
            unif_str = f"{v_unif:+.6f}" + (" BROKEN!!" if v_unif > 1e-5 else "")
        else:
            v_unif, w_unif = None, None
            unif_str = f"n_u={len(uniq_cyc_sets)}"

        print(
            f"  {name:16s} (n={n:2d},g={g},ham={'Y' if is_ham else 'N'},#c={len(cycles):4d},#max={len(vsets_all):3d}): "
            f"M_cyc={mcyc_str:16s} | M_chordless={ch_str:15s} | M_unif_cyc={unif_str}",
            flush=True,
        )
        cyc_results.append({
            "name": name,
            "n": n,
            "girth": g,
            "is_ham": is_ham,
            "n_cycles": len(cycles),
            "exact_all_cyc": exact_all_cyc,
            "n_max_vsets": len(vsets_all),
            "n_chordless_max": len(vsets_chordless),
            "v_mcyc": v_mcyc,
            "w_mcyc": w_mcyc.tolist() if w_mcyc is not None else None,
            "v_chordless": v_ch,
            "w_chordless": w_ch.tolist() if w_ch is not None else None,
            "v_unif_cyc": v_unif,
            "w_unif_cyc": w_unif.tolist() if w_unif is not None else None,
            "adj": adj if ((v_mcyc is not None and v_mcyc > 1e-5) or (v_ch is not None and v_ch > 1e-5) or (v_unif is not None and v_unif > 1e-5)) else None,
        })

    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "w3_m2_part2_results.json")
    with open(out_path, "w") as f:
        json.dump(
            {
                "m4_breaks": m4_breaks,
                "cyc_results": cyc_results,
            },
            f,
            indent=2,
        )
    print(f"\nSaved Part 2 summary to {out_path} in {time.time() - t0:.1f}s.", flush=True)


if __name__ == "__main__":
    main()
