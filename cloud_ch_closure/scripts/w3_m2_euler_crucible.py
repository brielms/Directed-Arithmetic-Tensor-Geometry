#!/usr/bin/env python3
"""W3-M2 Part 1: Decisive Crucible for (M_Euler_bound), (M_Euler_support), and Universal CFZ Circulation.

Tests:
  1. Single-LP exact check of (M_Euler_bound):
       max_{w >= 0, sum w = 1, phi} min_{(u,v) in E(A)} [ w(N_u) - w(S_v cap T_u) + phi(v) - phi(u) ]
     and unweighted w == 1/n check, plus Wave-2 specific killer weights.
  2. Exhaustive sweep over:
       - All named hosts: C_4, C_5, C_6, G6_bip, G8_marc, H_2, H_3, H_4, N_2, N_3, N_4,
         Circ_7(1,2), G_9, C_5[I_w], C_5[T_2,1^4], C_11(1,3), C_13(1,3), C_14(1,4), C_17(1,4),
         oriented Heawood graphs (n=14, girth >= 6).
       - ALL non-isomorphic SC C_3-free digraphs on n = 4 (1), n = 5, n = 6 (75).
       - Random & evolutionary SC C_3-free and girth >= 5 digraphs on n = 6..22.
  3. Exact LP check of (M_Euler_support):
       min_{f circ on E(A), sum f = 1} max_{z in [0,1]^S} sum_u lambda_u payoff_u(z; w)
     via its exact dual LP:
       max_{z in [0,1]^S, phi, t} t  s.t.  payoff_u(z; w) + phi(v) - phi(u) >= t  for all (u,v) in E(A).
  4. Universal Coupled CFZ Eulerian circulation bound & support tests on arbitrary reflexive A
     (obs6, obs6^op, T_5, Paley_7, digon graphs, random reflexive).
"""

from __future__ import annotations

import itertools
import json
import math
import os
import random
import sys
import time
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

VENV_CHECK = True


# ---------------------------------------------------------------------------
# Basic Digraph Utilities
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


def build_shells(adj: list[list[int]]):
    n = len(adj)
    N = [{j for j in range(n) if adj[i][j]} for i in range(n)]
    S = [{v for u in N[i] for v in N[u]} - {i} - N[i] for i in range(n)]
    T = [{v for u in S[i] for v in N[u]} - {i} - N[i] - S[i] for i in range(n)]
    S_edges = [(i, j) for i in range(n) for j in sorted(S[i])]
    e_idx = {e: idx for idx, e in enumerate(S_edges)}
    Gamma = {}
    T_pairs = []
    for i in range(n):
        for k in sorted(T[i]):
            g = {(i, j) for j in S[i] if k in N[j]} | {(j, k) for j in N[i] if k in S[j]}
            Gamma[(i, k)] = sorted(e_idx[e] for e in g)
            T_pairs.append((i, k))
    arcs = [(u, v) for u in range(n) for v in range(n) if adj[u][v]]
    return N, S, T, S_edges, e_idx, Gamma, T_pairs, arcs


# ---------------------------------------------------------------------------
# Named Graphs Library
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


def lex_blowup(base: list[list[int]], fibers: list[list[list[int]]]) -> list[list[int]]:
    offsets = []
    tot = 0
    for f in fibers:
        offsets.append(tot)
        tot += len(f)
    adj = [[0] * tot for _ in range(tot)]
    nb = len(base)
    for i in range(nb):
        fi = len(fibers[i])
        oi = offsets[i]
        for a in range(fi):
            for b in range(fi):
                adj[oi + a][oi + b] = fibers[i][a][b]
        for j in range(nb):
            if base[i][j]:
                fj = len(fibers[j])
                oj = offsets[j]
                for a in range(fi):
                    for b in range(fj):
                        adj[oi + a][oj + b] = 1
    return adj


def build_heawood_undirected() -> list[tuple[int, int]]:
    """Undirected Heawood graph (n=14, 3-regular bipartite girth-6 Fano incidence graph).
    Points 0..6, Lines 7..13; line 7+i contains points {i, i+1, i+3} mod 7.
    """
    edges = []
    for i in range(7):
        for s in (0, 1, 3):
            edges.append((i, 7 + (i + s) % 7))
    return edges


def build_heawood_orientations(rng: random.Random) -> list[tuple[str, list[list[int]]]]:
    out = []
    # 1. Cyclic Z_7-symmetric orientation: forward on s in {0, 1}, backward on s = 3
    adj1 = [[0] * 14 for _ in range(14)]
    for i in range(7):
        adj1[i][7 + i] = 1
        adj1[i][7 + (i + 1) % 7] = 1
        adj1[7 + (i + 3) % 7][i] = 1
    assert is_strongly_connected(adj1) and directed_girth(adj1) >= 6
    out.append(("Heawood_Z7_2f1b", adj1))

    # 2. Cyclic Z_7-symmetric: forward on s in {0, 3}, backward on s = 1
    adj2 = [[0] * 14 for _ in range(14)]
    for i in range(7):
        adj2[i][7 + i] = 1
        adj2[i][7 + (i + 3) % 7] = 1
        adj2[7 + (i + 1) % 7][i] = 1
    assert is_strongly_connected(adj2) and directed_girth(adj2) >= 6
    out.append(("Heawood_Z7_03f1b", adj2))

    # 3. Random strong orientations of Heawood
    edges = build_heawood_undirected()
    for trial in range(12):
        for _ in range(200):
            adj = [[0] * 14 for _ in range(14)]
            for u, v in edges:
                if rng.random() < 0.5:
                    adj[u][v] = 1
                else:
                    adj[v][u] = 1
            if is_strongly_connected(adj):
                out.append((f"Heawood_rand{trial}", adj))
                break
    return out


def enumerate_sc_c3free_noniso(n: int) -> list[list[list[int]]]:
    """Exact fast enumeration of all non-isomorphic SC C_3-free digraphs on n <= 6."""
    if n == 4:
        return [circulant(4, [1])]

    def canon(g):
        # Fast invariant bucketing to accelerate n=6 canonicalization
        degs = [(sum(g[i]), sum(g[k][i] for k in range(n))) for i in range(n)]
        groups: dict[tuple[int, int], list[int]] = {}
        for i, d in enumerate(degs):
            groups.setdefault(d, []).append(i)
        ordered_groups = [groups[k] for k in sorted(groups.keys())]
        best = None
        for prod in itertools.product(*(itertools.permutations(grp) for grp in ordered_groups)):
            perm = [v for tup in prod for v in tup]
            bits = tuple(g[perm[i]][perm[j]] for i in range(n) for j in range(n))
            if best is None or bits < best:
                best = bits
        return best

    seen = set()
    out = []

    # Partition by shortest directed cycle length L in [4..n]
    for L in range(4, n + 1):
        adj = [[0] * n for _ in range(n)]
        fixed = set()
        for i in range(L):
            u, v = i, (i + 1) % L
            adj[u][v] = 1
            fixed.add((min(u, v), max(u, v)))
        # Any chord on 0..L-1 creates a cycle of length < L!
        for i in range(L):
            for j in range(i + 1, L):
                fixed.add((i, j))
        free_pairs = [
            (i, j) for i in range(n) for j in range(i + 1, n) if (i, j) not in fixed
        ]

        def bt(idx: int):
            if idx == len(free_pairs):
                if is_strongly_connected(adj) and directed_girth(adj) == L:
                    c = canon(adj)
                    if c not in seen:
                        seen.add(c)
                        out.append([row[:] for row in adj])
                return
            u, v = free_pairs[idx]
            # 0: no edge
            bt(idx + 1)
            # 1: u -> v
            if not any(adj[v][k] and adj[k][u] for k in range(n)):
                adj[u][v] = 1
                bt(idx + 1)
                adj[u][v] = 0
            # 2: v -> u
            if not any(adj[u][k] and adj[k][v] for k in range(n)):
                adj[v][u] = 1
                bt(idx + 1)
                adj[v][u] = 0

        bt(0)
    return out


# ---------------------------------------------------------------------------
# PART 1A / 1B / 1C: Exact Single-LP Tests for (M_Euler_bound)
# ---------------------------------------------------------------------------


def test_euler_bound_fixed_w(adj: list[list[int]], w: np.ndarray):
    """Exact min-mean-cycle value of c_w(u, v) = w(N_u) - w(S_v cap T_u) over all directed cycles.
    Returns (mu_star, phi, best_cycle_flow_dict).
    mu_star > 0 <=> (M_Euler_bound) FAILS at (adj, w)!
    """
    n = len(adj)
    N, S, T, _, _, _, _, arcs = build_shells(adj)
    m = len(arcs)
    # Maximize t s.t. phi(v) - phi(u) - t >= -c_w(u,v)  <=>  t + phi(u) - phi(v) <= c_w(u,v)
    # Variables: [t, phi_0, ..., phi_{n-1}], with phi_0 = 0
    c = np.zeros(1 + n)
    c[0] = -1.0
    A_ub = np.zeros((m, 1 + n))
    b_ub = np.zeros(m)
    for idx, (u, v) in enumerate(arcs):
        cw = float(sum(w[j] for j in N[u]) - sum(w[j] for j in (S[v] & T[u])))
        A_ub[idx, 0] = 1.0
        A_ub[idx, 1 + u] = 1.0
        A_ub[idx, 1 + v] = -1.0
        b_ub[idx] = cw
    bounds = [(None, None)] + [(0.0, 0.0)] + [(None, None)] * (n - 1)
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
    if not res.success:
        return None, None, None
    mu = float(res.x[0])
    phi = res.x[1:]
    dual_f = -res.ineqlin.marginals if res.ineqlin is not None else np.zeros(m)
    f_dict = {arcs[i]: float(dual_f[i]) for i in range(m) if dual_f[i] > 1e-9}
    return mu, phi, f_dict


def test_euler_bound_opt_w(adj: list[list[int]], min_w: float = 0.0):
    """SINGLE-LP EXACT CHECK of whether there exists w >= min_w (sum w = 1) and phi breaking (M_Euler_bound):
      maximize t
      s.t.  w(N_u) - w(S_v cap T_u) + phi(v) - phi(u) >= t   for all (u, v) in E(A)
            sum_x w_x = 1,  w_x >= min_w,  phi(0) = 0.
    Returns (t_star, w_star, phi_star).
    If min_w == 0.0: t_star > 0  <=>  EXISTS strictly positive w > 0 breaking (M_Euler_bound)!
    """
    n = len(adj)
    N, S, T, _, _, _, _, arcs = build_shells(adj)
    m = len(arcs)
    # Variables: [t, w_0..w_{n-1}, phi_0..phi_{n-1}]
    nv = 1 + 2 * n
    c = np.zeros(nv)
    c[0] = -1.0
    A_ub = np.zeros((m, nv))
    b_ub = np.zeros(m)
    for idx, (u, v) in enumerate(arcs):
        # t - w(N_u) + w(S_v cap T_u) + phi(u) - phi(v) <= 0
        A_ub[idx, 0] = 1.0
        for j in N[u]:
            A_ub[idx, 1 + j] -= 1.0
        for j in (S[v] & T[u]):
            A_ub[idx, 1 + j] += 1.0
        A_ub[idx, 1 + n + u] += 1.0
        A_ub[idx, 1 + n + v] -= 1.0
    A_eq = np.zeros((1, nv))
    A_eq[0, 1 : 1 + n] = 1.0
    b_eq = np.array([1.0])
    bounds = (
        [(None, None)]
        + [(min_w, 1.0)] * n
        + [(0.0, 0.0)]
        + [(None, None)] * (n - 1)
    )
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
    if not res.success:
        return None, None, None
    t_star = float(res.x[0])
    w_star = res.x[1 : 1 + n]
    phi_star = res.x[1 + n : 1 + 2 * n]
    return t_star, w_star, phi_star


# ---------------------------------------------------------------------------
# PART 1D: Exact LP Test for (M_Euler_support) & Full (M)
# ---------------------------------------------------------------------------


def solve_euler_support_given_w(adj: list[list[int]], w: np.ndarray):
    """Exact LP for (M_Euler_support):
      V_euler(A, w) := min_{f circ on E(A), sum f = 1} max_{z in [0,1]^S} sum_u lambda_u payoff_u(z; w)
                     = max_{z in [0,1]^S, phi, t} { t : payoff_u(z; w) + phi(v) - phi(u) >= t  forall (u,v) in E(A) }.
    Returns (V_euler, z_star, phi_star, f_circ_dict, lam_vec).
    V_euler <= 0 <=> (M_Euler_support) HOLDS at (A, w)!
    V_euler > 0  <=> (M_Euler_support) FAILS at (A, w) (certified by (z_star, phi_star))!
    """
    n = len(adj)
    N, S, T, S_edges, e_idx, Gamma, T_pairs, arcs = build_shells(adj)
    ms = len(S_edges)
    nt = len(T_pairs)
    ma = len(arcs)
    # Variables: [t, z_0..z_{ms-1}, y_0..y_{nt-1}, phi_0..phi_{n-1}]
    # Constraints:
    #   (1) For each arc (u, v) in E(A):
    #       t - (w(N_u) - w(S_u) + sum_{j in S_u} w_j z_{u,j} - sum_{k in T_u} w_k y_{u,k}) + phi(u) - phi(v) <= 0
    #       <=> t - sum_{j in S_u} w_j z_{u,j} + sum_{k in T_u} w_k y_{u,k} + phi(u) - phi(v) <= w(N_u) - w(S_u)
    #   (2) For each (i, k) in T_pairs and e in Gamma[(i, k)]:
    #       z_e - y_{i,k} <= 0
    nv = 1 + ms + nt + n
    n_epi = sum(len(Gamma[p]) for p in T_pairs)
    rows = []
    cols = []
    vals = []
    b_ub = np.zeros(ma + n_epi)

    t_of_u = [[] for _ in range(n)]
    for tidx, (i, k) in enumerate(T_pairs):
        t_of_u[i].append((tidx, k))
    s_of_u = [[] for _ in range(n)]
    for sidx, (i, j) in enumerate(S_edges):
        s_of_u[i].append((sidx, j))
    const_u = [float(sum(w[j] for j in N[u]) - sum(w[j] for j in S[u])) for u in range(n)]

    for aidx, (u, v) in enumerate(arcs):
        rows.append(aidx)
        cols.append(0)
        vals.append(1.0)
        for sidx, j in s_of_u[u]:
            rows.append(aidx)
            cols.append(1 + sidx)
            vals.append(-float(w[j]))
        for tidx, k in t_of_u[u]:
            rows.append(aidx)
            cols.append(1 + ms + tidx)
            vals.append(float(w[k]))
        rows.append(aidx)
        cols.append(1 + ms + nt + u)
        vals.append(1.0)
        rows.append(aidx)
        cols.append(1 + ms + nt + v)
        vals.append(-1.0)
        b_ub[aidx] = const_u[u]

    r = ma
    for tidx, pair in enumerate(T_pairs):
        for e in Gamma[pair]:
            rows.append(r)
            cols.append(1 + e)
            vals.append(1.0)
            rows.append(r)
            cols.append(1 + ms + tidx)
            vals.append(-1.0)
            r += 1

    A_ub = csc_matrix((vals, (rows, cols)), shape=(ma + n_epi, nv))
    c = np.zeros(nv)
    c[0] = -1.0
    bounds = (
        [(None, None)]
        + [(0.0, 1.0)] * (ms + nt)
        + [(0.0, 0.0)]
        + [(None, None)] * (n - 1)
    )
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
    if not res.success:
        return None, None, None, None, None
    val = float(res.x[0])
    z_star = res.x[1 : 1 + ms]
    phi_star = res.x[1 + ms + nt :]
    dual_arc = -res.ineqlin.marginals[:ma] if res.ineqlin is not None else np.zeros(ma)
    f_dict = {arcs[i]: float(dual_arc[i]) for i in range(ma) if dual_arc[i] > 1e-8}
    lam = np.zeros(n)
    for (u, v), fv in f_dict.items():
        lam[u] += fv
    return val, z_star, phi_star, f_dict, lam


def solve_full_M_given_w(adj: list[list[int]], w: np.ndarray):
    """Exact LP for full Statement (M): max_{z in [0,1]^S} min_i payoff_i(z; w)."""
    n = len(adj)
    N, S, T, S_edges, e_idx, Gamma, T_pairs, _ = build_shells(adj)
    ms = len(S_edges)
    nt = len(T_pairs)
    nv = 1 + ms + nt
    n_epi = sum(len(Gamma[p]) for p in T_pairs)
    rows, cols, vals = [], [], []
    b_ub = np.zeros(n + n_epi)
    for i in range(n):
        rows.append(i)
        cols.append(0)
        vals.append(1.0)
        b_ub[i] = float(sum(w[j] for j in N[i]) - sum(w[j] for j in S[i]))
    for sidx, (i, j) in enumerate(S_edges):
        rows.append(i)
        cols.append(1 + sidx)
        vals.append(-float(w[j]))
    for tidx, (i, k) in enumerate(T_pairs):
        rows.append(i)
        cols.append(1 + ms + tidx)
        vals.append(float(w[k]))
    r = n
    for tidx, pair in enumerate(T_pairs):
        for e in Gamma[pair]:
            rows.append(r)
            cols.append(1 + e)
            vals.append(1.0)
            rows.append(r)
            cols.append(1 + ms + tidx)
            vals.append(-1.0)
            r += 1
    A_ub = csc_matrix((vals, (rows, cols)), shape=(n + n_epi, nv))
    c = np.zeros(nv)
    c[0] = -1.0
    bounds = [(None, None)] + [(0.0, 1.0)] * (ms + nt)
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
    if not res.success:
        return None, None, None
    p_opt = -res.ineqlin.marginals[:n] if res.ineqlin is not None else np.zeros(n)
    return float(res.x[0]), res.x[1 : 1 + ms], p_opt


def attack_euler_support_adversarial_w(adj: list[list[int]], rng: random.Random, restarts: int = 20):
    """Alternating LP + coordinate/Dirichlet ascent trying to break (M_Euler_support):
      max_{w > 0, sum w = 1} max_{z in [0,1]^S, phi} min_{(u,v) in E} [payoff_u(z; w) + phi(v) - phi(u)].
    Notice for fixed z, maximizing over (w, phi) is a SINGLE LP!
    """
    n = len(adj)
    N, S, T, S_edges, e_idx, Gamma, T_pairs, arcs = build_shells(adj)
    ms = len(S_edges)
    ma = len(arcs)

    def solve_w_phi_given_z(z: np.ndarray, min_w: float = 0.0):
        # payoff_u(z; w) = sum_j C[u, j] w_j
        C = np.zeros((n, n))
        for u in range(n):
            for j in N[u]:
                C[u, j] += 1.0
            for j in S[u]:
                C[u, j] -= 1.0
        for sidx, (u, j) in enumerate(S_edges):
            C[u, j] += float(z[sidx])
        for pair in T_pairs:
            u, k = pair
            mx = max(float(z[e]) for e in Gamma[pair])
            C[u, k] -= mx
        # max t s.t. (C w)_u + phi(v) - phi(u) >= t for all (u,v) in arcs, sum w = 1, w >= min_w
        nv = 1 + 2 * n
        c = np.zeros(nv)
        c[0] = -1.0
        A_ub = np.zeros((ma, nv))
        for aidx, (u, v) in enumerate(arcs):
            A_ub[aidx, 0] = 1.0
            A_ub[aidx, 1 : 1 + n] = -C[u, :]
            A_ub[aidx, 1 + n + u] += 1.0
            A_ub[aidx, 1 + n + v] -= 1.0
        A_eq = np.zeros((1, nv))
        A_eq[0, 1 : 1 + n] = 1.0
        bounds = [(None, None)] + [(min_w, 1.0)] * n + [(0.0, 0.0)] + [(None, None)] * (n - 1)
        res = linprog(c, A_ub=A_ub, b_ub=np.zeros(ma), A_eq=A_eq, b_eq=np.array([1.0]), bounds=bounds, method="highs")
        if not res.success:
            return -1e9, None
        return float(res.x[0]), res.x[1 : 1 + n]

    best_v = -1e9
    best_w = None
    best_z = None

    # Include w from (M_Euler_bound) opt_w if available!
    t_eb, w_eb, _ = test_euler_bound_opt_w(adj, min_w=1e-4)
    init_ws = [np.ones(n) / n]
    if w_eb is not None:
        init_ws.append(w_eb)
    for _ in range(restarts):
        scale = rng.choice([0.5, 1.5, 3.5, 7.0])
        w0 = np.array([math.exp(rng.uniform(-scale, scale)) for _ in range(n)])
        w0 /= w0.sum()
        init_ws.append(w0)

    for w0 in init_ws:
        w = w0.copy()
        for it in range(12):
            v, z, phi, _, _ = solve_euler_support_given_w(adj, w)
            if v is None:
                break
            if v > best_v:
                best_v, best_w, best_z = v, w.copy(), z.copy()
                if best_v > 1e-6:
                    # Verify strictly positive w
                    w_pos = 0.999 * w + 0.001 * (np.ones(n) / n)
                    vp, zp, _, _, _ = solve_euler_support_given_w(adj, w_pos)
                    if vp is not None and vp > 1e-7:
                        return vp, w_pos, zp
            # Also try perturbing z slightly or binary rounding z
            v2, w2 = solve_w_phi_given_z(z, min_w=1e-5)
            if w2 is None or v2 <= v + 1e-9:
                break
            w = w2
        # Also start from random z directly (including binary z)
    for _ in range(restarts):
        mode = rng.choice(["bin", "unif", "skew"])
        if mode == "bin":
            p = rng.uniform(0.2, 0.8)
            z = np.array([1.0 if rng.random() < p else 0.0 for _ in range(ms)])
        elif mode == "unif":
            z = np.array([rng.random() for _ in range(ms)])
        else:
            z = np.array([rng.choice([0.0, 0.5, 1.0]) for _ in range(ms)])
        v, w = solve_w_phi_given_z(z, min_w=1e-5)
        if w is None:
            continue
        for it in range(10):
            v_es, z2, _, _, _ = solve_euler_support_given_w(adj, w)
            if v_es is None:
                break
            if v_es > best_v:
                best_v, best_w, best_z = v_es, w.copy(), z2.copy()
                if best_v > 1e-6:
                    w_pos = 0.999 * w + 0.001 * (np.ones(n) / n)
                    vp, zp, _, _, _ = solve_euler_support_given_w(adj, w_pos)
                    if vp is not None and vp > 1e-7:
                        return vp, w_pos, zp
            v2, w2 = solve_w_phi_given_z(z2, min_w=1e-5)
            if w2 is None or v2 <= v_es + 1e-9:
                break
            w = w2

    return best_v, best_w, best_z


# ---------------------------------------------------------------------------
# Random / High-Girth Graph Generators
# ---------------------------------------------------------------------------


def build_random_sc_c3free(n: int, rng: random.Random, density: float = 1.0) -> list[list[int]] | None:
    for _ in range(200):
        adj = [[0] * n for _ in range(n)]
        pairs = [(u, v) for u in range(n) for v in range(n) if u != v]
        rng.shuffle(pairs)
        for u, v in pairs:
            if adj[v][u] or rng.random() > density:
                continue
            if not any(adj[v][k] and adj[k][u] for k in range(n)):
                adj[u][v] = 1
        if is_strongly_connected(adj):
            return adj
    return None


def build_random_sc_girth(n: int, min_girth: int, rng: random.Random) -> list[list[int]] | None:
    for _ in range(300):
        adj = [[0] * n for _ in range(n)]
        # Seed with a random Hamilton cycle so it's automatically strongly connected!
        perm = list(range(n))
        rng.shuffle(perm)
        for i in range(n):
            adj[perm[i]][perm[(i + 1) % n]] = 1
        pairs = [(u, v) for u in range(n) for v in range(n) if u != v and not adj[u][v] and not adj[v][u]]
        rng.shuffle(pairs)
        for u, v in pairs:
            if adj[v][u]:
                continue
            # Check shortest path from v to u: adding u->v keeps girth >= min_girth iff dist(v, u) >= min_girth - 1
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


# ---------------------------------------------------------------------------
# PART 1.4: Universal Coupled CFZ Eulerian Circulation Bound & Support Tests
# ---------------------------------------------------------------------------


def build_obs6() -> np.ndarray:
    obs6 = np.eye(6, dtype=int)
    for i, outs in enumerate([[4, 5], [0, 3], [0, 1], [0, 2, 5], [1, 2, 3], [1, 2, 4]]):
        for j in outs:
            obs6[i, j] = 1
    return obs6


def test_univ_cfz_euler(name: str, A: np.ndarray, rng: random.Random):
    """Test Universal Coupled CFZ Eulerian circulation bounds & Eulerian circulation support:
    For any reflexive A:
      E_compat(A) = {(i,j) : i != j, A[j,i] == 0}
      A_asym = {(u,v) : u != v, A[u,v] == 1, A[v,u] == 0}
      A_strict = {(u,v) : u != v, A[u,v] == 1}
    Check:
      (1) Pure Type-2 zero-gap circulation: does A have a cycle/circulation on {(u,v) in A : A(u) subseteq A^-(v)}?
      (2) One-arc Type-2 upper bound: for circulation f on A_strict (or A_asym):
            sum_u lambda_u UnivCFZ_u(A, z; w) <= sum_{(u,v)} f(u,v) * w(E_compat(v) cap A(u))
          (always >= 0; equals 0 iff supported on A(u) subseteq A^-(v)).
      (3) (UnivCFZ_Euler_support) on A_asym AND on A_strict:
            For adversarial w > 0, does there ALWAYS exist a circulation f >= 0 on A_asym (or A_strict)
            with marginal lambda_u such that max_z sum_u lambda_u UnivCFZ_u(A, z; w) == 0?
            Equivalently, test dual LP:
              max_{z in [0,1]^E, phi, t} t  s.t.  UnivCFZ_u(A, z; w) + phi(v) - phi(u) >= t  forall (u,v) in arcs.
            Wait: z = 0 gives t = 0; t > 0 <=> (UnivCFZ_Euler_support) FAILS at (A, w)!
    """
    n = A.shape[0]
    E = [(i, j) for i in range(n) for j in range(n) if i != j and A[j, i] == 0]
    e_idx = {e: idx for idx, e in enumerate(E)}
    K_pairs = []
    Gamma = {}
    for i in range(n):
        for k in range(n):
            if A[i, k] == 1:
                continue
            g = set()
            for j in range(n):
                if A[i, j] == 1 and (j, k) in e_idx:
                    g.add(e_idx[(j, k)])
                if (i, j) in e_idx and A[j, k] == 1:
                    g.add(e_idx[(i, j)])
            gs = sorted(g)
            Gamma[(i, k)] = gs
            if gs:
                K_pairs.append((i, k))

    # Zero-gap arcs: A[u,v] == 1, u != v, and E_compat(v) cap A(u) == empty
    zero_gap_arcs = []
    for u in range(n):
        Au = {j for j in range(n) if A[u, j] == 1}
        for v in range(n):
            if u != v and A[u, v] == 1:
                Ecv = {j for j in range(n) if j != v and A[j, v] == 0}
                if len(Ecv & Au) == 0:
                    zero_gap_arcs.append((u, v))
    # Check if zero_gap_arcs has a directed cycle
    has_zg_cycle = False
    zg_adj = [[0] * n for _ in range(n)]
    for u, v in zero_gap_arcs:
        zg_adj[u][v] = 1
    if zero_gap_arcs:
        for s in range(n):
            seen = set()
            q = [v for v in range(n) if zg_adj[s][v]]
            for x in q:
                if x == s:
                    has_zg_cycle = True
                    break
                if x in seen:
                    continue
                seen.add(x)
                for y in range(n):
                    if zg_adj[x][y]:
                        q.append(y)
            if has_zg_cycle:
                break

    def check_euler_support_univ(arcs, trials=25):
        if not arcs:
            return None, None
        m = len(E)
        nk = len(K_pairs)
        ma = len(arcs)

        def solve_z_phi(w):
            nv = 1 + m + nk + n
            n_epi = sum(len(Gamma[p]) for p in K_pairs)
            rows, cols, vals = [], [], []
            e_of_u = [[] for _ in range(n)]
            for idx, (i, j) in enumerate(E):
                e_of_u[i].append((idx, j))
            k_of_u = [[] for _ in range(n)]
            for pidx, (i, k) in enumerate(K_pairs):
                k_of_u[i].append((pidx, k))
            for aidx, (u, v) in enumerate(arcs):
                rows.append(aidx)
                cols.append(0)
                vals.append(1.0)
                for idx, j in e_of_u[u]:
                    rows.append(aidx)
                    cols.append(1 + idx)
                    vals.append(-float(w[j]))
                for pidx, k in k_of_u[u]:
                    rows.append(aidx)
                    cols.append(1 + m + pidx)
                    vals.append(float(w[k]))
                rows.append(aidx)
                cols.append(1 + m + nk + u)
                vals.append(1.0)
                rows.append(aidx)
                cols.append(1 + m + nk + v)
                vals.append(-1.0)
            r = ma
            for pidx, pair in enumerate(K_pairs):
                for e in Gamma[pair]:
                    rows.append(r)
                    cols.append(1 + e)
                    vals.append(1.0)
                    rows.append(r)
                    cols.append(1 + m + pidx)
                    vals.append(-1.0)
                    r += 1
            A_ub = csc_matrix((vals, (rows, cols)), shape=(ma + n_epi, nv))
            c = np.zeros(nv)
            c[0] = -1.0
            bounds = [(None, None)] + [(0.0, 1.0)] * (m + nk) + [(0.0, 0.0)] + [(None, None)] * (n - 1)
            res = linprog(c, A_ub=A_ub, b_ub=np.zeros(ma + n_epi), bounds=bounds, method="highs")
            if not res.success:
                return None, None
            return float(res.x[0]), res.x[1 : 1 + m]

        def solve_w_phi(z):
            C = np.zeros((n, n))
            for idx, (i, j) in enumerate(E):
                C[i, j] += float(z[idx])
            for pair in K_pairs:
                i, k = pair
                C[i, k] -= max(float(z[e]) for e in Gamma[pair])
            nv = 1 + 2 * n
            c = np.zeros(nv)
            c[0] = -1.0
            A_ub = np.zeros((ma, nv))
            for aidx, (u, v) in enumerate(arcs):
                A_ub[aidx, 0] = 1.0
                A_ub[aidx, 1 : 1 + n] = -C[u, :]
                A_ub[aidx, 1 + n + u] += 1.0
                A_ub[aidx, 1 + n + v] -= 1.0
            A_eq = np.zeros((1, nv))
            A_eq[0, 1 : 1 + n] = 1.0
            bounds = [(None, None)] + [(1e-5, 1.0)] * n + [(0.0, 0.0)] + [(None, None)] * (n - 1)
            res = linprog(c, A_ub=A_ub, b_ub=np.zeros(ma), A_eq=A_eq, b_eq=np.array([1.0]), bounds=bounds, method="highs")
            if not res.success:
                return -1e9, None
            return float(res.x[0]), res.x[1 : 1 + n]

        best_val = -1e9
        best_w = None
        for t in range(trials):
            if t == 0:
                w = np.ones(n) / n
            else:
                sc = rng.choice([1.0, 3.0, 6.0])
                w = np.array([math.exp(rng.uniform(-sc, sc)) for _ in range(n)])
                w /= w.sum()
            for _ in range(6):
                v, z = solve_z_phi(w)
                if v is None:
                    break
                if v > best_val:
                    best_val = v
                    best_w = w.copy()
                if v > 1e-6:
                    return best_val, best_w
                v2, w2 = solve_w_phi(z)
                if w2 is None or v2 <= v + 1e-9:
                    break
                w = w2
            # Also try random z
            z0 = np.array([rng.choice([0.0, 1.0]) if t % 2 == 0 else rng.random() for _ in range(m)])
            v2, w2 = solve_w_phi(z0)
            if w2 is not None:
                v, _ = solve_z_phi(w2)
                if v is not None and v > best_val:
                    best_val = v
                    best_w = w2.copy()
                    if v > 1e-6:
                        return best_val, best_w
        return best_val, best_w

    asym_arcs = [(u, v) for u in range(n) for v in range(n) if u != v and A[u, v] == 1 and A[v, u] == 0]
    strict_arcs = [(u, v) for u in range(n) for v in range(n) if u != v and A[u, v] == 1]
    v_asym, w_asym = check_euler_support_univ(asym_arcs)
    v_strict, w_strict = check_euler_support_univ(strict_arcs) if len(strict_arcs) != len(asym_arcs) else (v_asym, w_asym)
    return {
        "name": name,
        "n": n,
        "n_zero_gap_arcs": len(zero_gap_arcs),
        "has_zero_gap_cycle": has_zg_cycle,
        "max_val_asym_euler_support": v_asym,
        "max_val_strict_euler_support": v_strict,
        "w_asym": w_asym.tolist() if w_asym is not None else None,
    }


def main():
    t0 = time.time()
    rng = random.Random(20270102)
    print("=" * 80)
    print("W3-M2 PART 1: EXACT EULERIAN CIRCULATION BOUND (M_Euler_bound) & SUPPORT CRUCIBLE")
    print("=" * 80, flush=True)

    # 1. Build named graphs
    c5 = circulant(5, [1])
    I1 = [[0]]
    I2 = [[0, 0], [0, 0]]
    T2 = [[0, 1], [0, 0]]

    named_graphs: list[tuple[str, list[list[int]]]] = [
        ("C_4", circulant(4, [1])),
        ("C_5", c5),
        ("C_6", circulant(6, [1])),
        ("G6_bip", build_g6_bip()),
        ("Circ_7(1,2)", circulant(7, [1, 2])),
        ("N_2=C_8(1,3)", circulant(8, [1, 3])),
        ("G8_marc", build_g8_marc()),
        ("H_2", build_handle_circle(2)),
        ("G_9", build_g9_canon()),
        ("N_3=C_11(1,2,4)", circulant(11, [1, 2, 4])),
        ("H_3", build_handle_circle(3)),
        ("N_4=C_14(1,2,3,5)", circulant(14, [1, 2, 3, 5])),
        ("H_4", build_handle_circle(4)),
        ("C_5[I_2,1^4]", lex_blowup(c5, [I2, I1, I1, I1, I1])),
        ("C_5[T_2,1^4]", lex_blowup(c5, [T2, I1, I1, I1, I1])),
        ("C_11(1,3)", circulant(11, [1, 3])),
        ("C_13(1,3)", circulant(13, [1, 3])),
        ("C_14(1,4)", circulant(14, [1, 4])),
        ("C_17(1,4)", circulant(17, [1, 4])),
    ]
    named_graphs.extend(build_heawood_orientations(rng))

    print("\n[SECTION 1A] SINGLE-LP TEST OF (M_Euler_bound) ON ALL NAMED HOSTS:")
    print(f"  {'Host':20s} {'n':>3s} {'m':>3s} {'g':>2s} | {'unw_mu':>10s} | {'opt_t(w>=0)':>11s} | {'opt_t(w>=1e-4)':>14s} | Status")
    print("  " + "-" * 86)

    eb_breaks = []
    for name, adj in named_graphs:
        assert is_c3_free(adj) and is_strongly_connected(adj), f"{name} invalid!"
        n = len(adj)
        m = sum(sum(r) for r in adj)
        g = directed_girth(adj)
        mu_unw, phi_unw, _ = test_euler_bound_fixed_w(adj, np.ones(n) / n)
        t_opt, w_opt, phi_opt = test_euler_bound_opt_w(adj, min_w=0.0)
        t_pos, w_pos, phi_pos = test_euler_bound_opt_w(adj, min_w=1e-4)
        status = "SURVIVES"
        if mu_unw > 1e-9:
            status = "BROKEN (UNWEIGHTED!)"
        elif t_opt > 1e-9:
            status = "BROKEN (WEIGHTED!)"
        print(
            f"  {name:20s} {n:3d} {m:3d} {g:2d} | {mu_unw:+10.6f} | {t_opt:+11.6f} | {t_pos:+14.6f} | {status}",
            flush=True,
        )
        if t_opt > 1e-9:
            eb_breaks.append({
                "name": name,
                "n": n,
                "m": m,
                "girth": g,
                "unw_mu": mu_unw,
                "opt_t": t_opt,
                "opt_t_pos": t_pos,
                "w_pos": w_pos.tolist(),
                "phi_pos": phi_pos.tolist(),
                "adj": adj,
            })

    # Specific Wave-2 killer weights check!
    print("\n[SECTION 1B] SPECIFIC WAVE-2 KILLER WEIGHTS ON (M_Euler_bound) & (M_Euler_support):")
    specific = [
        ("H_2_W2_killer", build_handle_circle(2), [30, 10, 19, 20, 17, 19, 10, 2, 4]),
        ("G8_marc_W2_killer", build_g8_marc(), [13, 20, 20, 4, 1, 1, 11, 11]),
        ("G6_bip_W1_killer", build_g6_bip(), [3, 3, 3, 1, 1, 1]),
        ("H_3_W2_killer", build_handle_circle(3), [41, 3, 42, 38, 32, 9, 42, 34, 2, 40, 1, 8]),
    ]
    for name, adj, w_int in specific:
        w = np.array(w_int, dtype=float)
        w /= w.sum()
        mu, phi, f_eb = test_euler_bound_fixed_w(adj, w)
        v_es, _, _, f_es, lam_es = solve_euler_support_given_w(adj, w)
        v_m, _, p_m = solve_full_M_given_w(adj, w)
        print(
            f"  {name:20s}: Euler_bound mu={mu:+.6f} | Euler_support V={v_es:+.6f} | full(M) V={v_m:+.6f}",
            flush=True,
        )

    # 2. Exhaustive n = 4, 5, 6 (ALL 75 non-iso SC C_3-free digraphs!)
    print("\n[SECTION 1C] EXHAUSTIVE SWEEP OVER ALL NON-ISO SC C_3-FREE DIGRAPHS n = 4, 5, 6:")
    for n_ex in [4, 5, 6]:
        graphs = enumerate_sc_c3free_noniso(n_ex)
        n_unw_break = 0
        n_w_break = 0
        max_unw = -1e9
        max_opt = -1e9
        best_g = None
        for idx, adj in enumerate(graphs):
            mu_u, _, _ = test_euler_bound_fixed_w(adj, np.ones(n_ex) / n_ex)
            t_o, w_o, phi_o = test_euler_bound_opt_w(adj, min_w=0.0)
            if mu_u > max_unw:
                max_unw = mu_u
            if t_o > max_opt:
                max_opt = t_o
                best_g = (idx, adj, mu_u, t_o, w_o, phi_o)
            if mu_u > 1e-9:
                n_unw_break += 1
            if t_o > 1e-9:
                n_w_break += 1
                t_p, w_p, phi_p = test_euler_bound_opt_w(adj, min_w=1e-4)
                eb_breaks.append({
                    "name": f"SC_n{n_ex}_#{idx}",
                    "n": n_ex,
                    "m": sum(sum(r) for r in adj),
                    "girth": directed_girth(adj),
                    "unw_mu": mu_u,
                    "opt_t": t_o,
                    "opt_t_pos": t_p,
                    "w_pos": w_p.tolist(),
                    "phi_pos": phi_p.tolist(),
                    "adj": adj,
                })
        print(
            f"  n={n_ex}: total={len(graphs):3d} | unw_breaks={n_unw_break:3d} (max={max_unw:+.6f}) | "
            f"weighted_breaks={n_w_break:3d} (max={max_opt:+.6f})",
            flush=True,
        )

    # 3. Random C_3-free (n=7..22) and Random girth >= 5 (n=10..22)
    print("\n[SECTION 1D] RANDOM SC C_3-FREE (n=7..20) & GIRTH >= 5 (n=10..22) SWEEP ON (M_Euler_bound):")
    rand_hosts = []
    for n_r in [7, 8, 9, 10, 12, 15, 18, 20]:
        n_w_b = 0
        n_u_b = 0
        tested = 0
        max_u = -1e9
        max_w = -1e9
        for k in range(30):
            dens = rng.choice([0.4, 0.7, 1.0])
            adj = build_random_sc_c3free(n_r, rng, density=dens)
            if adj is None:
                continue
            tested += 1
            mu_u, _, _ = test_euler_bound_fixed_w(adj, np.ones(n_r) / n_r)
            t_o, w_o, phi_o = test_euler_bound_opt_w(adj, min_w=0.0)
            max_u = max(max_u, mu_u)
            max_w = max(max_w, t_o)
            if mu_u > 1e-9:
                n_u_b += 1
            if t_o > 1e-9:
                n_w_b += 1
                if len(rand_hosts) < 30:
                    t_p, w_p, phi_p = test_euler_bound_opt_w(adj, min_w=1e-4)
                    rand_hosts.append((f"randC3_n{n_r}_#{k}", adj, mu_u, t_p, w_p, phi_p))
        print(
            f"  rand C_3-free n={n_r:2d}: tested={tested:2d} | unw_breaks={n_u_b:2d} (max={max_u:+.5f}) | "
            f"w_breaks={n_w_b:2d} (max={max_w:+.5f})",
            flush=True,
        )

    for g_req in [5, 6]:
        for n_r in [10, 12, 14, 16, 18, 20, 22]:
            if g_req == 6 and n_r < 12:
                continue
            n_w_b = 0
            n_u_b = 0
            tested = 0
            max_u = -1e9
            max_w = -1e9
            for k in range(25):
                adj = build_random_sc_girth(n_r, g_req, rng)
                if adj is None:
                    continue
                tested += 1
                mu_u, _, _ = test_euler_bound_fixed_w(adj, np.ones(n_r) / n_r)
                t_o, w_o, phi_o = test_euler_bound_opt_w(adj, min_w=0.0)
                max_u = max(max_u, mu_u)
                max_w = max(max_w, t_o)
                if mu_u > 1e-9:
                    n_u_b += 1
                if t_o > 1e-9:
                    n_w_b += 1
                    if len(rand_hosts) < 50:
                        t_p, w_p, phi_p = test_euler_bound_opt_w(adj, min_w=1e-4)
                        rand_hosts.append((f"randG{g_req}_n{n_r}_#{k}", adj, mu_u, t_p, w_p, phi_p))
            print(
                f"  rand girth>={g_req} n={n_r:2d}: tested={tested:2d} | unw_breaks={n_u_b:2d} (max={max_u:+.5f}) | "
                f"w_breaks={n_w_b:2d} (max={max_w:+.5f})",
                flush=True,
            )

    # 4. IMMEDIATELY TEST (M_Euler_support) across ALL (M_Euler_bound) breakers + hard hosts!
    print("\n[SECTION 1E] TESTING (M_Euler_support) AT (M_Euler_bound) COUNTEREXAMPLES + ADVERSARIAL w:")
    es_targets: list[tuple[str, list[list[int]], np.ndarray | None]] = []
    for item in eb_breaks[:25]:
        es_targets.append((item["name"] + "_ebW", item["adj"], np.array(item["w_pos"])))
    for rname, radj, _, _, rw, _ in rand_hosts[:15]:
        es_targets.append((rname + "_ebW", radj, rw))

    # Fixed-w check first
    print("  --- Fixed-w check at (M_Euler_bound) counterexamples ---")
    for name, adj, w in es_targets[:20]:
        v_es, _, _, f_es, lam_es = solve_euler_support_given_w(adj, w)
        v_m, _, _ = solve_full_M_given_w(adj, w)
        supp_sz = int(np.sum(lam_es > 1e-6))
        print(
            f"  {name:26s} (n={len(adj):2d}): V_euler_supp={v_es:+.6f} (|supp|={supp_sz:2d}) | V_full_M={v_m:+.6f}",
            flush=True,
        )

    # Adversarial w attack on (M_Euler_support)!
    print("  --- Adversarial w optimization against (M_Euler_support) ---")
    adv_hosts = [
        ("G6_bip", build_g6_bip()),
        ("G8_marc", build_g8_marc()),
        ("H_2", build_handle_circle(2)),
        ("H_3", build_handle_circle(3)),
        ("G_9", build_g9_canon()),
        ("N_2=C_8(1,3)", circulant(8, [1, 3])),
        ("N_3=C_11(1,2,4)", circulant(11, [1, 2, 4])),
        ("C_11(1,3)", circulant(11, [1, 3])),
        ("C_13(1,3)", circulant(13, [1, 3])),
        ("C_14(1,4)", circulant(14, [1, 4])),
        ("Heawood_Z7_2f1b", build_heawood_orientations(random.Random(1))[0][1]),
    ]
    # Add first few n=6 and random breakers
    for item in eb_breaks[:4]:
        if item["n"] <= 7:
            adv_hosts.append((item["name"], item["adj"]))
    for rname, radj, _, _, _, _ in rand_hosts[:6]:
        if len(radj) <= 14:
            adv_hosts.append((rname, radj))

    es_breaks = []
    for name, adj in adv_hosts:
        bv, bw, bz = attack_euler_support_adversarial_w(adj, rng, restarts=25)
        st = "BROKEN!!" if bv > 1e-6 else "SURVIVES"
        print(f"  {name:22s} (n={len(adj):2d}): max V_euler_supp = {bv:+.7f} | {st}", flush=True)
        if bv > 1e-6:
            es_breaks.append({"name": name, "n": len(adj), "val": bv, "w": bw.tolist(), "adj": adj})

    # 5. Universal Coupled CFZ Eulerian Circulation Tests
    print("\n[SECTION 1F] UNIVERSAL COUPLED CFZ EULERIAN CIRCULATION TESTS (obs6, obs6^op, T_5, Paley_7, digons):")
    obs6 = build_obs6()
    obs6_op = obs6.T.copy()
    T5 = np.eye(5, dtype=int)
    for i in range(5):
        T5[i, (i + 1) % 5] = 1
        T5[i, (i + 2) % 5] = 1
    P7 = np.eye(7, dtype=int)
    qr7 = {(x * x) % 7 for x in range(1, 7)}
    for i in range(7):
        for j in range(7):
            if i != j and (j - i) % 7 in qr7:
                P7[i, j] = 1
    C3 = np.eye(3, dtype=int)
    for i in range(3):
        C3[i, (i + 1) % 3] = 1
    obs6_op_dig = obs6_op.copy()
    obs6_op_dig[0, 4] = 1
    obs6_op_dig[4, 0] = 1

    univ_hosts = [
        ("C_3", C3),
        ("T_5=C_5(1,2)", T5),
        ("obs6", obs6),
        ("obs6^op", obs6_op),
        ("obs6^op+dig(0,4)", obs6_op_dig),
        ("Paley_7", P7),
    ]
    # Also add 5 random reflexive graphs with digons + C_3s on n=6,7,8
    for k in range(5):
        nr = [6, 6, 7, 7, 8][k]
        A = np.eye(nr, dtype=int)
        for i in range(nr):
            for j in range(nr):
                if i != j and rng.random() < 0.45:
                    A[i, j] = 1
        univ_hosts.append((f"randRefl_n{nr}_{k}", A))

    univ_results = []
    for name, A in univ_hosts:
        r = test_univ_cfz_euler(name, A, rng)
        univ_results.append(r)
        print(
            f"  {name:18s} (n={r['n']}): zero_gap_arcs={r['n_zero_gap_arcs']:2d} (cyc={str(r['has_zero_gap_cycle']):5s}) | "
            f"asym_euler_supp max={r['max_val_asym_euler_support']:+.6f} | "
            f"strict_euler_supp max={r['max_val_strict_euler_support']:+.6f}",
            flush=True,
        )

    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "w3_m2_part1_results.json")
    with open(out_path, "w") as f:
        json.dump(
            {
                "eb_breaks_count": len(eb_breaks),
                "eb_breaks_summary": [
                    {k: v for k, v in item.items() if k != "adj"} for item in eb_breaks[:40]
                ],
                "es_breaks": es_breaks,
                "univ_results": univ_results,
            },
            f,
            indent=2,
        )
    print(f"\nSaved summary to {out_path} in {time.time() - t0:.1f}s.", flush=True)


if __name__ == "__main__":
    main()
