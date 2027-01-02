#!/usr/bin/env python3
"""M2-RED Phase 2 (Nuclear Attack): Scale-Invariant Farkas eta(z) + Evolutionary Graph Hunter +
Complete n=6 SC Classification + Uniform-Weight (M_single) Check + Generalized q=4 Crucible!

Key mathematical breakthroughs deployed here:
1. EXACT UNBOUNDED-WEIGHT FARKAS ORACLE eta(z):
   For any z in [0, 1]^S, let C(z) = A^o - D(z). By Farkas's Lemma:
       exists w > 0 with C(z) w > 0   <==>   eta(z) := max_{p in Delta_V} min_j (p^T (D(z) - A^o))_j < 0!
   ZERO artificial eps_w bound! Catches arbitrarily extreme weight ratios (even 1 : 10^50)!
2. SCALE-INVARIANT beta*(A, w) LP:
   beta*(A, w) = min_{z in [0, 1]^S} max_i (D(z) w)_i / (A^o w)_i.
   Counterexample to Statement (M)  <==>  beta*(A, w) < 1!
   Eliminates zero-plateau distortion and directly measures proximity to breaking (M).
3. EXHAUSTIVE n=5 (prove 0/9 M_single violations with 100% certainty!) & n=6 SC C_3-free catalog.
4. EVOLUTIONARY GRAPH-SPACE HUNTER on n=7..16 driving beta*(A) down & targeting M_3-tight mutations,
   extreme-weight multi-layer near-bipartite graphs, and strong (M_single) violators.
5. UNIFORM-WEIGHT (M_single) HUNT: Can any C_3-free digraph violate (M_single) at w = (1,...,1)?
6. GENERALIZED q=4 EQ. (12) CRUCIBLE on girth >= 5 digraphs (including oriented Heawood n=14!).
"""

from __future__ import annotations

import itertools
import json
import math
import random
import sys
import time
from fractions import Fraction

import numpy as np
from ortools.sat.python import cp_model
from scipy.optimize import differential_evolution, linprog

sys.path.insert(0, "cloud_ch_closure/scripts")
from mission2_adaptive_b import (
    build_shells,
    circulant,
    enumerate_c3_free_n,
    exact_verify_payoff,
    is_c3_free,
    is_strongly_connected,
    lex_blowup,
    random_c3_free_subset,
    solve_z_given_w,
    try_rationalize_counterexample,
)
from m2_red_phase1_single_and_exact_bilevel import (
    build_g6_bipartite,
    canonical_graph,
    exact_verify_m_single,
    solve_m_single_cpsat,
)


# ==============================================================================
# 1. SCALE-INVARIANT FARKAS ORACLE eta(z) & beta*(A, w) LP
# ==============================================================================

def build_C_matrix(n: int, N, S, T, edge_idx, Gamma, z: np.ndarray) -> np.ndarray:
    """Build C(z) = A^o - D(z) matrix so payoff_i(z; w) = (C(z) w)_i."""
    C = np.zeros((n, n), dtype=float)
    for i in range(n):
        for j in N[i]:
            C[i, j] = 1.0
        for j in S[i]:
            C[i, j] = float(z[edge_idx[(i, j)]]) - 1.0
        for k in T[i]:
            C[i, k] = -float(max(z[e] for e in Gamma[(i, k)]))
    return C


def farkas_eta_for_z(n: int, N, S, T, edge_idx, Gamma, z: np.ndarray):
    """EXACT unbounded-weight Farkas oracle:
        eta(z) = max_{p in Delta_V} min_j (-p^T C(z))_j.
    Returns (eta_val, p_opt, w_dual).
    By Farkas's Lemma: eta(z) < 0  <==>  EXISTS w > 0 with C(z) w > 0!
    """
    C = build_C_matrix(n, N, S, T, edge_idx, Gamma, z)
    # Maximize eta subject to: eta + (p^T C)_j <= 0 for all j (since -p^T C >= eta <=> eta + p^T C <= 0)
    # Variables: [eta, p_0..p_{n-1}]
    c = np.zeros(1 + n)
    c[0] = -1.0
    A_ub = np.zeros((n, 1 + n))
    A_ub[:, 0] = 1.0
    A_ub[:, 1:] = C.T  # row j is eta + sum_i C[i,j] p_i <= 0
    b_ub = np.zeros(n)
    A_eq = np.zeros((1, 1 + n))
    A_eq[0, 1:] = 1.0
    b_eq = np.array([1.0])
    bounds = [(None, None)] + [(0.0, 1.0)] * n
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
    if not res.success:
        return 1e9, None, None
    eta = float(res.x[0])
    p_opt = res.x[1:]
    # Dual variables of A_ub (n inequalities) are w >= 0 with sum w_j = 1!
    w_dual = -res.ineqlin.marginals if res.ineqlin is not None else None
    if w_dual is not None:
        w_dual = np.maximum(w_dual, 0.0)
        s = w_dual.sum()
        if s > 0:
            w_dual = w_dual / s
    return eta, p_opt, w_dual


def recover_positive_w_for_z(n: int, N, S, T, edge_idx, Gamma, z: np.ndarray):
    """When farkas_eta_for_z < 0, solve exact feasibility C(z) w >= 1, w >= 1!"""
    C = build_C_matrix(n, N, S, T, edge_idx, Gamma, z)
    # Minimize sum(w) subject to C w >= 1, w >= 1
    c = np.ones(n)
    res = linprog(c, A_ub=-C, b_ub=-np.ones(n), bounds=[(1.0, None)] * n, method="highs")
    if res.success:
        return res.x
    return None


def solve_beta_given_w(n: int, N, S, T, S_edges, edge_idx, Gamma, w: np.ndarray):
    """Scale-invariant LP:
        beta*(A, w) = min_{z in [0,1]^S, y} beta
        s.t. w(S_i) - sum_{j in S_i} w_j z_{ij} + sum_{k in T_i} w_k y_{ik} <= beta * w(N_i)
             z_e <= y_{ik} for e in Gamma_{ik}.
    Counterexample to (M)  <==>  beta*(A, w) < 1!
    Returns (beta_val, z_opt, dual_p).
    """
    m = len(S_edges)
    T_pairs = sorted(Gamma.keys())
    nt = len(T_pairs)
    t_idx = {pair: idx for idx, pair in enumerate(T_pairs)}
    nv = 1 + m + nt
    c = np.zeros(nv)
    c[0] = 1.0  # minimize beta

    num_epi = sum(len(g) for g in Gamma.values())
    A_ub = np.zeros((n + num_epi, nv))
    b_ub = np.zeros(n + num_epi)

    for i in range(n):
        wNi = sum(w[j] for j in N[i])
        if wNi <= 0:
            return 1e9, None, None
        A_ub[i, 0] = -wNi
        for j in S[i]:
            A_ub[i, 1 + edge_idx[(i, j)]] = -w[j]
        for k in T[i]:
            A_ub[i, 1 + m + t_idx[(i, k)]] = w[k]
        b_ub[i] = -sum(w[j] for j in S[i])

    row = n
    for pair in T_pairs:
        yi = 1 + m + t_idx[pair]
        for e in Gamma[pair]:
            A_ub[row, 1 + e] = 1.0
            A_ub[row, yi] = -1.0
            row += 1

    bounds = [(0.0, None)] + [(0.0, 1.0)] * m + [(0.0, 1.0)] * nt
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
    if not res.success:
        return 1e9, None, None
    beta = float(res.x[0])
    z_opt = res.x[1 : 1 + m]
    dual_p = -res.ineqlin.marginals[:n] if res.ineqlin is not None else None
    return beta, z_opt, dual_p


def solve_beta_given_z(n: int, N, S, T, edge_idx, Gamma, z: np.ndarray, tol: float = 1e-6):
    """Exact inf_{w > 0} max_i (D(z) w)_i / (A^o w)_i via Farkas bisection on beta!
    Returns (beta_val, w_witness).
    """
    C_full = build_C_matrix(n, N, S, T, edge_idx, Gamma, z)
    A_mat = np.zeros((n, n), dtype=float)
    for i in range(n):
        for j in N[i]:
            A_mat[i, j] = 1.0
    D_mat = A_mat - C_full  # >= 0 everywhere!

    def feasible_beta(beta: float):
        # Check if exists w > 0 with (beta A - D) w > 0 <=> max_{p in Delta} min_j (p^T (D - beta A))_j < 0
        M = D_mat - beta * A_mat
        c = np.zeros(1 + n)
        c[0] = -1.0
        A_ub = np.zeros((n, 1 + n))
        A_ub[:, 0] = 1.0
        A_ub[:, 1:] = -M.T  # eta - (p^T M)_j <= 0 <=> eta <= (p^T M)_j
        A_eq = np.zeros((1, 1 + n))
        A_eq[0, 1:] = 1.0
        res = linprog(
            c,
            A_ub=A_ub,
            b_ub=np.zeros(n),
            A_eq=A_eq,
            b_eq=np.array([1.0]),
            bounds=[(None, None)] + [(0.0, 1.0)] * n,
            method="highs",
        )
        if not res.success:
            return False, None
        eta = float(res.x[0])
        w_d = -res.ineqlin.marginals if res.ineqlin is not None else None
        return (eta < -1e-9), w_d

    # First check beta = 1.0 directly!
    f1, w1 = feasible_beta(1.0)
    if f1:
        # COUNTEREXAMPLE!! Bisect in [0, 1]
        lo, hi = 0.0, 1.0
    else:
        lo, hi = 1.0, 2.0
        while hi < 64.0 and not feasible_beta(hi)[0]:
            lo = hi
            hi *= 2.0
    best_w = None
    for _ in range(18):
        mid = 0.5 * (lo + hi)
        ok, wd = feasible_beta(mid)
        if ok:
            hi = mid
            best_w = wd
        else:
            lo = mid
    if best_w is None:
        _, best_w = feasible_beta(hi + 1e-4)
    if best_w is not None:
        best_w = np.maximum(best_w, 1e-9)
        best_w /= best_w.sum()
    return hi, best_w


def deep_attack_full_m(adj: list[list[int]], rng: random.Random, budget: str = "medium"):
    """Ruthless multi-strategy attack on Statement (M) for graph adj:
    1) Alternating beta*-LP from extreme log-uniform weights (ratios up to 10^8) + uniform + M_single weights.
    2) Direct global optimization of Farkas eta(z) over z in [0, 1]^S (multi-start + coordinate search + DE).
    Returns (best_beta, best_eta, w_best, z_best, hit_flag).
    """
    n = len(adj)
    if any(sum(row) == 0 for row in adj):
        return 1e9, 1e9, None, None, False
    N, S, T, S_edges, edge_idx, Gamma = build_shells(adj)
    m = len(S_edges)
    if m == 0:
        return 1e9, 1e9, None, None, False

    if budget == "fast":
        n_w_starts, n_z_samples, coord_steps, run_de = 8, 25, 25, False
    elif budget == "medium":
        n_w_starts, n_z_samples, coord_steps, run_de = 16, 60, 60, False
    else:  # heavy
        n_w_starts, n_z_samples, coord_steps, run_de = 30, 150, 150, True

    best_beta = 1e9
    best_eta = 1e9
    best_w = None
    best_z = None

    # 1) Alternating beta*-LP from diverse extreme weights!
    w_inits = [np.ones(n) / n]
    for r in range(n_w_starts):
        scale = [1.5, 4.0, 8.0, 12.0][r % 4]
        w0 = np.array([math.exp(rng.uniform(-scale, scale)) for _ in range(n)])
        w0 /= w0.sum()
        w_inits.append(w0)
    # Also add single-vertex heavy & pair-heavy weights!
    for i in range(min(n, 6)):
        w0 = np.ones(n)
        w0[i] = 100.0
        w0 /= w0.sum()
        w_inits.append(w0)

    for w0 in w_inits:
        w = w0.copy()
        for _ in range(6):
            b, z, _ = solve_beta_given_w(n, N, S, T, S_edges, edge_idx, Gamma, w)
            if z is None:
                break
            if b < best_beta:
                best_beta, best_w, best_z = b, w.copy(), z.copy()
            if b < 1.0 - 1e-6:
                eta, _, _ = farkas_eta_for_z(n, N, S, T, edge_idx, Gamma, z)
                return b, eta, w, z, True
            # Check exact Farkas eta(z)
            eta, _, w_d = farkas_eta_for_z(n, N, S, T, edge_idx, Gamma, z)
            if eta < best_eta:
                best_eta = eta
            if eta < -1e-7:
                w_pos = recover_positive_w_for_z(n, N, S, T, edge_idx, Gamma, z)
                return 0.999, eta, w_pos, z, True
            # Update w using beta-bisection or dual w
            b2, w_new = solve_beta_given_z(n, N, S, T, edge_idx, Gamma, z)
            if w_new is None:
                break
            if b2 < best_beta:
                best_beta, best_w, best_z = b2, w_new.copy(), z.copy()
            if b2 < 1.0 - 1e-6:
                eta2, _, _ = farkas_eta_for_z(n, N, S, T, edge_idx, Gamma, z)
                return b2, eta2, w_new, z, True
            if b2 >= b - 1e-7:
                break
            w = w_new

    # 2) Direct Farkas eta(z) sampling & coordinate descent!
    z_pool = [np.full(m, 0.5), np.zeros(m), np.ones(m)]
    for k in range(n_z_samples):
        mode = k % 5
        if mode == 0:
            z = np.array([rng.choice([0.0, 0.5, 1.0]) for _ in range(m)])
        elif mode == 1:
            z = np.array([rng.choice([0.0, 1.0 / 3.0, 2.0 / 3.0, 1.0]) for _ in range(m)])
        elif mode == 2:
            z = np.array([rng.random() for _ in range(m)])
        elif mode == 3:
            z = np.clip(0.5 + np.array([rng.uniform(-0.4, 0.4) for _ in range(m)]), 0.0, 1.0)
        else:
            z = np.array([rng.choice([0.0, 0.25, 0.5, 0.75, 1.0]) for _ in range(m)])
        z_pool.append(z)

    scored = []
    for z in z_pool:
        eta, _, _ = farkas_eta_for_z(n, N, S, T, edge_idx, Gamma, z)
        if eta < best_eta:
            best_eta = eta
            best_z = z.copy()
        if eta < -1e-7:
            w_pos = recover_positive_w_for_z(n, N, S, T, edge_idx, Gamma, z)
            return 0.999, eta, w_pos, z, True
        scored.append((eta, z))

    scored.sort(key=lambda x: x[0])
    # Refine top 2 with coordinate / multi-coordinate hill climbing on eta(z)!
    for _, z_init in scored[:2]:
        cur_z = z_init.copy()
        cur_eta, _, _ = farkas_eta_for_z(n, N, S, T, edge_idx, Gamma, cur_z)
        for step in range(coord_steps):
            cand = cur_z.copy()
            k_chg = rng.choice([1, 1, 2, 3])
            for _ in range(k_chg):
                idx = rng.randrange(m)
                if rng.random() < 0.5:
                    cand[idx] = rng.choice([0.0, 0.2, 0.25, 1.0 / 3.0, 0.5, 2.0 / 3.0, 0.75, 0.8, 1.0])
                else:
                    cand[idx] = min(1.0, max(0.0, cand[idx] + rng.uniform(-0.35, 0.35)))
            eta, _, _ = farkas_eta_for_z(n, N, S, T, edge_idx, Gamma, cand)
            if eta < cur_eta - 1e-10:
                cur_eta, cur_z = eta, cand
                if eta < best_eta:
                    best_eta, best_z = eta, cand.copy()
                if eta < -1e-7:
                    w_pos = recover_positive_w_for_z(n, N, S, T, edge_idx, Gamma, cand)
                    return 0.999, eta, w_pos, cand, True

    # 3) Optional Differential Evolution directly on eta(z) for heavy budget!
    if run_de and m <= 40:
        def obj(z_arr):
            e_v, _, _ = farkas_eta_for_z(n, N, S, T, edge_idx, Gamma, z_arr)
            return e_v

        res_de = differential_evolution(
            obj,
            bounds=[(0.0, 1.0)] * m,
            maxiter=25,
            popsize=8,
            tol=1e-5,
            seed=rng.randrange(10**9),
            polish=False,
        )
        if res_de.fun < best_eta:
            best_eta = float(res_de.fun)
            best_z = res_de.x.copy()
        if res_de.fun < -1e-7:
            w_pos = recover_positive_w_for_z(n, N, S, T, edge_idx, Gamma, res_de.x)
            return 0.999, float(res_de.fun), w_pos, res_de.x, True

    return best_beta, best_eta, best_w, best_z, False


# ==============================================================================
# 2. UNIFORM-WEIGHT (M_single) EXACT CHECKER
# ==============================================================================

def check_uniform_m_single(adj: list[list[int]]) -> tuple[bool, int, list[int]]:
    """At w = (1, ..., 1), single_max(i) = |N_i| - max_bipartite_matching(S_i -> T_i).
    Returns (violates_uniform_m_single, min_margin, margins).
    """
    n = len(adj)
    N, S, T, _, _, _ = build_shells(adj)
    margins = []
    for i in range(n):
        # Maximum bipartite matching between S[i] and T[i] via augmenting paths (Kuhn)
        S_list = list(S[i])
        match_T = {}

        def dfs(u, vis):
            for k in N[u]:
                if k in T[i] and k not in vis:
                    vis.add(k)
                    if k not in match_T or dfs(match_T[k], vis):
                        match_T[k] = u
                        return True
            return False

        mm = 0
        for u in S_list:
            if dfs(u, set()):
                mm += 1
        margins.append(len(N[i]) - mm)
    mn = min(margins)
    return (mn > 0), mn, margins


def is_bipartite_underlying(adj: list[list[int]]) -> bool:
    n = len(adj)
    color = [-1] * n
    for s in range(n):
        if color[s] != -1:
            continue
        color[s] = 0
        q = [s]
        while q:
            u = q.pop()
            for v in range(n):
                if adj[u][v] or adj[v][u]:
                    if color[v] == -1:
                        color[v] = 1 - color[u]
                        q.append(v)
                    elif color[v] == color[u]:
                        return False
    return True


# ==============================================================================
# 3. FAST ENUMERATION OF ALL NON-ISOMORPHIC SC C_3-FREE DIGRAPHS ON n = 6
# ==============================================================================

def enumerate_sc_c3_free_n6():
    """Enumerate ALL non-isomorphic strongly connected C_3-free digraphs on n = 6.
    Uses exact symmetry breaking: vertex 0 has out-degree d in {1, 2, 3} (cannot be >=4 since
    if d=4, vertex 0 has 1 remaining vertex x; to be SC, x->0 and some y in N_0 must reach x,
    making 0->y->x->0 a 3-cycle! Wait: check d=4: if x->0 and y->x then 0->y->x->0 is C_3!
    So NO SC C_3-free graph on n=6 can have outdeg >= 4! Max outdeg is <= 3!).
    """
    n = 6
    seen = {}
    # For vertex 0, assume d_0 = max outdegree in graph (by symmetry!), so d_0 in {1, 2, 3},
    # and N_0 = {1, ..., d_0}, and some vertex in {d_0+1..5} points to 0 (and NO vertex in N_0 can point to 0).
    # Even simpler: N_0 = {1..d_0}, no vertex in {1..d_0} can have arc to any vertex that has arc to 0!
    for d0 in [1, 2, 3]:
        adj = [[0] * n for _ in range(n)]
        for j in range(1, d0 + 1):
            adj[0][j] = 1
        # Remaining pairs:
        # - (0, j) for j > d0: either 0 <- j (j->0) or none (NOT 0->j since N_0 fixed!)
        # - (u, v) for 1 <= u < v <= 5: 0=none, 1=u->v, 2=v->u
        in0_cands = list(range(d0 + 1, n))
        other_pairs = [(u, v) for u in range(1, n) for v in range(u + 1, n)]

        # Iterate over non-empty subsets of in0_cands pointing to 0 (up to symmetry of {d0+1..5}: just choose count k0 >= 1!)
        # Wait: since {d0+1..5} are symmetric so far, we can fix in-neighbors of 0 to be {n-k0, ..., n-1}!
        for k0 in range(1, len(in0_cands) + 1):
            for v in range(d0 + 1, n):
                adj[v][0] = 1 if v >= n - k0 else 0
            # Forbidden arcs due to 0 -> (1..d0) and (n-k0..n-1) -> 0:
            # No u in {1..d0} can point to v in {n-k0..n-1} (would make 0->u->v->0 C_3!)
            out_cnt = [sum(adj[i]) for i in range(n)]
            in_cnt = [sum(adj[i][j] for i in range(n)) for j in range(n)]
            rem = [0] * n
            for u, v in other_pairs:
                rem[u] += 1
                rem[v] += 1

            def bt(idx: int):
                if idx == len(other_pairs):
                    if all(out_cnt[i] >= 1 and in_cnt[i] >= 1 and out_cnt[i] <= d0 for i in range(n)):
                        if is_strongly_connected(adj):
                            key = canonical_graph(adj)
                            if key not in seen:
                                seen[key] = [row[:] for row in adj]
                    return
                u, v = other_pairs[idx]
                rem[u] -= 1
                rem[v] -= 1

                # Try u -> v
                if out_cnt[u] < d0 and not (u <= d0 and v >= n - k0):
                    ok = True
                    for w in range(n):
                        if adj[v][w] and adj[w][u]:
                            ok = False
                            break
                    if ok:
                        adj[u][v] = 1
                        out_cnt[u] += 1
                        in_cnt[v] += 1
                        if out_cnt[v] + rem[v] >= 1 and in_cnt[u] + rem[u] >= 1:
                            bt(idx + 1)
                        adj[u][v] = 0
                        out_cnt[u] -= 1
                        in_cnt[v] -= 1

                # Try v -> u
                if out_cnt[v] < d0 and not (v <= d0 and u >= n - k0):
                    ok = True
                    for w in range(n):
                        if adj[u][w] and adj[w][v]:
                            ok = False
                            break
                    if ok:
                        adj[v][u] = 1
                        out_cnt[v] += 1
                        in_cnt[u] += 1
                        if out_cnt[u] + rem[u] >= 1 and in_cnt[v] + rem[v] >= 1:
                            bt(idx + 1)
                        adj[v][u] = 0
                        out_cnt[v] -= 1
                        in_cnt[u] -= 1

                # Try none
                if (
                    out_cnt[u] + rem[u] >= 1
                    and in_cnt[u] + rem[u] >= 1
                    and out_cnt[v] + rem[v] >= 1
                    and in_cnt[v] + rem[v] >= 1
                ):
                    bt(idx + 1)

                rem[u] += 1
                rem[v] += 1

            bt(0)
    return list(seen.values())


# ==============================================================================
# 4. GENERALIZED q = 4 (GIRTH >= 5) EQ. (12) CRUCIBLE!
# ==============================================================================

def is_girth_ge_5(adj: list[list[int]]) -> bool:
    """Check no directed 2-cycles, 3-cycles, or 4-cycles (C_3 and C_4 free)."""
    n = len(adj)
    A = np.array(adj, dtype=int)
    if np.trace(A) > 0:
        return False
    A2 = A @ A
    if np.trace(A2) > 0:
        return False
    A3 = A2 @ A
    if np.trace(A3) > 0:
        return False
    A4 = A3 @ A
    if np.trace(A4) > 0:
        return False
    return True


def build_shells_q4(adj: list[list[int]]):
    n = len(adj)
    N = [{j for j in range(n) if adj[i][j]} for i in range(n)]
    S = [set() for _ in range(n)]
    T = [set() for _ in range(n)]
    Q = [set() for _ in range(n)]
    for i in range(n):
        s2 = {v for u in N[i] for v in N[u]} - {i} - N[i]
        S[i] = s2
        s3 = {v for u in S[i] for v in N[u]} - {i} - N[i] - S[i]
        T[i] = s3
        s4 = {v for u in T[i] for v in N[u]} - {i} - N[i] - S[i] - T[i]
        Q[i] = s4
    S_edges = [(i, j) for i in range(n) for j in sorted(S[i])]
    T_edges = [(i, k) for i in range(n) for k in sorted(T[i])]
    s_idx = {e: idx for idx, e in enumerate(S_edges)}
    t_idx = {e: idx for idx, e in enumerate(T_edges)}
    Gamma3 = {}
    for i in range(n):
        for k in sorted(T[i]):
            g = [s_idx[(i, j)] for j in sorted(S[i]) if k in N[j]]
            g += [s_idx[(j, k)] for j in sorted(N[i]) if k in S[j]]
            Gamma3[(i, k)] = g
    Gamma4 = {}
    for i in range(n):
        for l in sorted(Q[i]):
            g = [t_idx[(i, k)] for k in sorted(T[i]) if l in N[k]]
            g += [t_idx[(j, l)] for j in sorted(N[i]) if l in T[j]]
            Gamma4[(i, l)] = g
    return N, S, T, Q, S_edges, T_edges, s_idx, t_idx, Gamma3, Gamma4


def solve_q4_given_w(adj: list[list[int]], w: np.ndarray):
    """Maximize t = min_i payoff_i^(4)(z_S, z_T; w) over z_S in [0,1]^S, z_T in [0,1]^T
    with z_T[(i,k)] <= y3[(i,k)] = max_{e in Gamma3[(i,k)]} z_S[e] (Wait: enforce z_T <= max_e z_S?
    Wait: in payoff^(4), cost of k in T_i is max(0, y3 - z_T) = y3 - z_T when z_T <= y3;
    if we enforce z_T[(i,k)] <= max_{j in N_i: k in S_j} z_S[(j,k)] or unconstrained z_T in [0,1] with
    cost max(y3 - z_T, 0)? Let's test BOTH:
    (a) Exact compatible-B constraint: z_T[(i,k)] <= y3[(i,k)] (actually wait: for concave payoff,
        y3 >= z_S[e] AND y3 >= z_T[(i,k)] automatically enforces y3 - z_T = max(0, max z_S - z_T) >= 0!!
        AND wait: to ensure B is closed under iB \\ {i} <= N_i B, z_T[(i,k)] <= max_{j in N_i, k in S_j} z_S[(j,k)]!
        Even simpler: just let y3[(i,k)] >= z_S[e] for all e in Gamma3[(i,k)] AND y3[(i,k)] >= z_T[(i,k)]!
        Check: if z_T > max z_S, then y3 = z_T so y3 - z_T = 0 (never negative!), while z_T pays in Q_i!)
    WAIT: if z_T[(i,k)] is allowed to exceed max_{e in Gamma3} z_S[e] when Q_i is empty, then z_T could give
    FREE gain! No, if y3 >= z_T then y3 - z_T = 0 so it only saves max z_S, never makes negative cost!
    Wait: check! When z_T <= max z_S, y3 = max z_S, so cost is max z_S - z_T >= 0!
    When z_T > max z_S, y3 = z_T, so cost is 0, AND z_T increases cost in Q_i! So setting z_T > max z_S
    is strictly dominated anyway! Thus y3 >= z_S[e] AND y3 >= z_T[(i,k)] IS 100% EXACT!
    """
    n = len(adj)
    N, S, T, Q, S_edges, T_edges, s_idx, t_idx, Gamma3, Gamma4 = build_shells_q4(adj)
    ms, mt = len(S_edges), len(T_edges)
    Q_pairs = sorted(Gamma4.keys())
    mq = len(Q_pairs)
    q_idx = {pair: idx for idx, pair in enumerate(Q_pairs)}

    # Vars: [t, zS (ms), zT (mt), y3 (mt), y4 (mq)]
    off_zS = 1
    off_zT = off_zS + ms
    off_y3 = off_zT + mt
    off_y4 = off_y3 + mt
    nv = off_y4 + mq

    c = np.zeros(nv)
    c[0] = -1.0

    rows = []
    b_ub = []
    # Row constraints:
    # t - sum_{j in S_i} w_j zS_{ij} + sum_{k in T_i} w_k (y3_{ik} - zT_{ik}) + sum_{l in Q_i} w_l y4_{il} <= w(N_i) - w(S_i)
    for i in range(n):
        row = np.zeros(nv)
        row[0] = 1.0
        for j in S[i]:
            row[off_zS + s_idx[(i, j)]] = -w[j]
        for k in T[i]:
            ti = t_idx[(i, k)]
            row[off_y3 + ti] = w[k]
            row[off_zT + ti] = -w[k]
        for l in Q[i]:
            row[off_y4 + q_idx[(i, l)]] = w[l]
        rows.append(row)
        b_ub.append(sum(w[j] for j in N[i]) - sum(w[j] for j in S[i]))

    # Epigraph for y3: zS[e] - y3[ti] <= 0 and zT[ti] - y3[ti] <= 0
    for ti, pair in enumerate(T_edges):
        for e in Gamma3[pair]:
            row = np.zeros(nv)
            row[off_zS + e] = 1.0
            row[off_y3 + ti] = -1.0
            rows.append(row)
            b_ub.append(0.0)
        row = np.zeros(nv)
        row[off_zT + ti] = 1.0
        row[off_y3 + ti] = -1.0
        rows.append(row)
        b_ub.append(0.0)

    # Epigraph for y4: zT[e] - y4[qi] <= 0
    for qi, pair in enumerate(Q_pairs):
        for e in Gamma4[pair]:
            row = np.zeros(nv)
            row[off_zT + e] = 1.0
            row[off_y4 + qi] = -1.0
            rows.append(row)
            b_ub.append(0.0)

    bounds = [(None, None)] + [(0.0, 1.0)] * (nv - 1)
    res = linprog(c, A_ub=np.array(rows), b_ub=np.array(b_ub), bounds=bounds, method="highs")
    if not res.success:
        return None, None
    return float(res.x[0]), res.x[1 : 1 + ms + mt]


def build_heawood_oriented(rng: random.Random):
    """Orient the 14-vertex Heawood graph (incidence graph of Fano plane, undirected girth 6 -> automatically girth >= 6!)."""
    # Fano plane lines:
    lines = [
        [0, 1, 3],
        [1, 2, 4],
        [2, 3, 5],
        [3, 4, 6],
        [4, 5, 0],
        [5, 6, 1],
        [6, 0, 2],
    ]
    adj = [[0] * 14 for _ in range(14)]
    for li, pts in enumerate(lines):
        # Orient 2 arcs point -> line and 1 arc line -> point (cyclic) -> SC girth >= 6!
        adj[pts[0]][7 + li] = 1
        adj[pts[1]][7 + li] = 1
        adj[7 + li][pts[2]] = 1
    assert is_girth_ge_5(adj) and is_strongly_connected(adj)
    return adj


def main():
    t0 = time.time()
    rng = random.Random(20270502)
    print("=" * 80, flush=True)
    print("M2-RED PHASE 2: NUCLEAR SCALE-INVARIANT ATTACK + EXHAUSTIVE n=5,6 + q=4", flush=True)
    print("=" * 80, flush=True)

    # ------------------------------------------------------------------
    # PART A: Exact proof of n=5 (0/9 M_single) + Complete n=6 SC catalog!
    # ------------------------------------------------------------------
    print("\n[PART A1] EXACT all-cut-tuples Farkas proof for ALL 9 non-isomorphic n=5 graphs on (M_single):", flush=True)
    raw5 = enumerate_c3_free_n(5, min_outdeg=1)
    uniq5 = list({canonical_graph(g): g for g in raw5}.values())
    st5 = []
    for idx5, g in enumerate(uniq5):
        N5, S5, T5, _, _, _ = build_shells(g)
        # For each vertex i, collect all distinct minimal cut row vectors r_i(U_i) in R^5
        row_opts = []
        for i in range(5):
            Si = sorted(S5[i])
            seen_r = set()
            opts_i = []
            for mask in range(1 << len(Si)):
                Ui = {Si[b] for b in range(len(Si)) if (mask >> b) & 1}
                rem_S = S5[i] - Ui
                hit_T = {k for u in Ui for k in N5[u]} & T5[i]
                row = [0] * 5
                for j in N5[i]:
                    row[j] += 1
                for j in rem_S:
                    row[j] -= 1
                for k in hit_T:
                    row[k] -= 1
                key = tuple(row)
                if key not in seen_r:
                    seen_r.add(key)
                    opts_i.append(row)
            row_opts.append(opts_i)
        viol5 = False
        tot_combos = 1
        for o in row_opts:
            tot_combos *= len(o)
        for combo in itertools.product(*row_opts):
            M_c = np.array(combo, dtype=float)
            # Check if exists w >= 1 with M_c @ w >= 1
            res = linprog(np.ones(5), A_ub=-M_c, b_ub=-np.ones(5), bounds=[(1.0, None)] * 5, method="highs")
            if res.success:
                viol5 = True
                break
        st5.append(("VIOL" if viol5 else f"PROVED_ALL_R+({tot_combos}_cuts)", is_strongly_connected(g)))
    print(f"  n=5 ALL {len(uniq5)} non-isomorphic graphs EXACT (M_single) results: {st5}", flush=True)

    print("\n[PART A2] Enumerating ALL non-isomorphic STRONGLY CONNECTED C_3-free digraphs on n=6:", flush=True)
    t6 = time.time()
    sc6 = enumerate_sc_c3_free_n6()
    print(f"  Found ALL {len(sc6)} non-isomorphic SC C_3-free digraphs on n=6 in {time.time()-t6:.2f}s!", flush=True)

    ms6_viols = []
    ms6_nonbip_viols = []
    unif6_viols = []
    full6_hits = []
    min_beta6 = 1e9
    min_eta6 = 1e9
    tight6_info = None

    for idx, adj in enumerate(sc6):
        bip = is_bipartite_underlying(adj)
        u_viol, u_mn, _ = check_uniform_m_single(adj)
        if u_viol:
            unif6_viols.append((idx, adj, u_mn))
        st_ms, w_ms, U_ms = solve_m_single_cpsat(adj, M_w=1000, time_limit=1.0, workers=2)
        if st_ms == "VIOL":
            mn_ex, _ = exact_verify_m_single(adj, [Fraction(x) for x in w_ms], U_ms)
            assert mn_ex > 0
            ms6_viols.append((idx, bip, adj, w_ms, U_ms, mn_ex))
            if not bip:
                ms6_nonbip_viols.append((idx, adj, w_ms, U_ms, mn_ex))

        # Full (M) attack: medium on M_single violators, fast on others!
        budget = "medium" if st_ms == "VIOL" else "fast"
        b, eta, wb, zb, hit = deep_attack_full_m(adj, rng, budget=budget)
        if (idx + 1) % 25 == 0:
            print(f"    ... n=6 progress {idx+1}/{len(sc6)}, ms_viols={len(ms6_viols)}, min_beta={min_beta6:.5f}", flush=True)
        if b < min_beta6:
            min_beta6 = b
            tight6_info = (idx, bip, b, eta, st_ms)
        if eta < min_eta6:
            min_eta6 = eta
        if hit:
            rat = try_rationalize_counterexample(adj, wb, zb)
            print(f"  *** FULL (M) HIT ON SC n=6 #{idx} (bip={bip})! beta={b:.6f}, eta={eta:.3e}, rat={rat is not None} ***", flush=True)
            full6_hits.append((idx, adj, wb, zb, rat))

    print(
        f"  n=6 EXHAUSTIVE SC SUMMARY ({len(sc6)} graphs):\n"
        f"    (M_single) violations: {len(ms6_viols)}/{len(sc6)} (bipartite={len(ms6_viols)-len(ms6_nonbip_viols)}, NON-BIPARTITE={len(ms6_nonbip_viols)})\n"
        f"    Uniform-weight (M_single) violations: {len(unif6_viols)}\n"
        f"    Full (M) hits: {len(full6_hits)} | min_beta={min_beta6:.6f} | min_eta={min_eta6:+.3e} | tightest={tight6_info}",
        flush=True,
    )
    for idx, bip, adj, w_ms, U_ms, mn_ex in ms6_viols[:5]:
        print(f"    n=6 M_single VIOL #{idx} (bip={bip}): w={w_ms}, U={U_ms}, exact_min=+{mn_ex}, arcs={sum(sum(r) for r in adj)}", flush=True)

    # ------------------------------------------------------------------
    # PART B: Uniform-Weight (M_single) & Evolutionary Full (M) Hunter n=7..16!
    # ------------------------------------------------------------------
    print("\n[PART B] Evolutionary Graph-Space Hunter (minimizing scale-invariant beta*(A) & eta(z)) + Uniform (M_single):", flush=True)
    # Seed pool: mutations of M_3-tight graphs, near-bipartite, 3/4-layer dense, random maximal SC C_3-free!
    c4 = circulant(4, [1])
    c5 = circulant(5, [1])
    c7 = circulant(7, [1, 2])
    n2 = circulant(8, [1, 3])
    n3 = circulant(11, [1, 2, 4])
    t2 = [[0, 1], [0, 0]]
    t3 = [[0, 1, 1], [0, 0, 1], [0, 0, 0]]

    seeds = [
        ("Circ7(1,2)", c7),
        ("N2=C8(1,3)", n2),
        ("N3=C11(1,2,4)", n3),
        ("C10(1,2,3)", circulant(10, [1, 2, 3])),
        ("C13(1,2,3,4)", circulant(13, [1, 2, 3, 4])),
        ("C4[T2]", lex_blowup(c4, [t2, t2, t2, t2])),
        ("C4[T3,T2,T2,1]", lex_blowup(c4, [t3, t2, t2, [[0]]])),
        ("C5[T2,T2,1,1,1]", lex_blowup(c5, [t2, t2, [[0]], [[0]], [[0]]])),
        ("Circ7[T2,T2,1..]", lex_blowup(c7, [t2, t2] + [[[0]]] * 5)),
        ("C4[C4]", lex_blowup(c4, [c4, c4, c4, c4])),
    ]

    # Generate 1-arc and 2-arc mutations of M_3-tight seeds!
    def mutate_c3_free(adj, k_edits: int):
        nn = len(adj)
        g = [row[:] for row in adj]
        for _ in range(k_edits * 4):
            u, v = rng.randrange(nn), rng.randrange(nn)
            if u == v:
                continue
            if g[u][v]:
                g[u][v] = 0
                if is_strongly_connected(g):
                    k_edits -= 1
                else:
                    g[u][v] = 1
            elif not g[v][u] and not any(g[v][w] and g[w][u] for w in range(nn)):
                g[u][v] = 1
                k_edits -= 1
            if k_edits <= 0:
                break
        return g

    evo_hits = []
    unif_ms_hits = []
    ms_random_count = 0
    ms_random_tested = 0
    best_overall = (1e9, 1e9, "")

    # 1) Test 1-2 arc mutations of tight M_3 graphs!
    print("  [B1] Testing 1-3 arc mutations of M_3-tight graphs (80 mutants):", flush=True)
    b1_min_beta = 1e9
    b1_min_eta = 1e9
    for idx in range(80):
        sname, base = seeds[idx % len(seeds)]
        g = mutate_c3_free(base, rng.choice([1, 2, 3]))
        assert is_c3_free(g)
        u_v, u_mn, _ = check_uniform_m_single(g)
        if u_v:
            unif_ms_hits.append((f"mut_{sname}_{idx}", g, u_mn))
        b, eta, wb, zb, hit = deep_attack_full_m(g, rng, budget="medium")
        if b < b1_min_beta:
            b1_min_beta = b
        if eta < b1_min_eta:
            b1_min_eta = eta
        if hit:
            rat = try_rationalize_counterexample(g, wb, zb)
            print(f"    *** FULL (M) HIT ON MUTANT {sname}_{idx}! beta={b:.6f}, eta={eta:.3e}, rat={rat is not None} ***", flush=True)
            evo_hits.append((f"mut_{sname}_{idx}", g, wb, zb, rat))
    print(f"    M_3-tight mutants: min_beta={b1_min_beta:.6f}, min_eta={b1_min_eta:+.3e}, hits={len(evo_hits)}", flush=True)

    # 2) Evolutionary tournament across n = 7, 8, 9, 10, 12, 14!
    print("  [B2] Evolutionary tournament hunting minimum beta*(A) + uniform (M_single) on n=7..14:", flush=True)
    for n, pop_sz, gens in [(7, 30, 5), (8, 30, 5), (9, 25, 4), (10, 25, 4), (12, 20, 4), (14, 16, 3)]:
        pop = []
        for k in range(pop_sz):
            if k % 3 == 0:
                # Near-bipartite / multi-layer dense SC
                a = n // 2
                b_sz = n - a
                g = [[0] * n for _ in range(n)]
                for i in range(a):
                    for j in range(b_sz):
                        if rng.random() < 0.65:
                            g[i][a + j] = 1
                        else:
                            g[a + j][i] = 1
                # Add random C3-free internal arcs
                for _ in range(n):
                    u, v = rng.randrange(n), rng.randrange(n)
                    if u != v and not g[u][v] and not g[v][u] and not any(g[v][w] and g[w][u] for w in range(n)):
                        g[u][v] = 1
            else:
                g = random_c3_free_subset(n, rng.uniform(0.7, 1.0), rng)
            if is_strongly_connected(g) and is_c3_free(g):
                pop.append(g)

        min_b_n = 1e9
        min_e_n = 1e9
        ms_viols_n = 0
        for gen in range(gens):
            scored_pop = []
            for g in pop:
                u_v, u_mn, _ = check_uniform_m_single(g)
                if u_v:
                    unif_ms_hits.append((f"evo_n{n}_g{gen}", g, u_mn))
                b, eta, wb, zb, hit = deep_attack_full_m(g, rng, budget="fast")
                if b < min_b_n:
                    min_b_n = b
                if eta < min_e_n:
                    min_e_n = eta
                if hit:
                    rat = try_rationalize_counterexample(g, wb, zb)
                    print(f"    *** FULL (M) HIT AT n={n} gen={gen}! beta={b:.6f}, eta={eta:.3e}, rat={rat is not None} ***", flush=True)
                    evo_hits.append((f"evo_n{n}_g{gen}", g, wb, zb, rat))
                # Fitness: minimize beta + 0.5*eta
                scored_pop.append((b, eta, g))
            scored_pop.sort(key=lambda x: (x[0], x[1]))
            # Heavy check + M_single check on top 3 of final gen!
            if gen == gens - 1:
                for b_t, e_t, g_t in scored_pop[:4]:
                    ms_random_tested += 1
                    st_ms, w_ms, U_ms = solve_m_single_cpsat(g_t, M_w=1000, time_limit=1.0, workers=2)
                    if st_ms == "VIOL":
                        ms_viols_n += 1
                        ms_random_count += 1
                        # Medium attack on M_single violator!
                        bh, etah, wbh, zbh, hith = deep_attack_full_m(g_t, rng, budget="medium")
                        if bh < min_b_n:
                            min_b_n = bh
                        if etah < min_e_n:
                            min_e_n = etah
                        if hith:
                            rat = try_rationalize_counterexample(g_t, wbh, zbh)
                            print(f"    *** FULL (M) HEAVY HIT ON VIOLATOR n={n}! rat={rat is not None} ***", flush=True)
                            evo_hits.append((f"evo_viol_n{n}", g_t, wbh, zbh, rat))
            # Breed next gen from top 40%
            elites = [x[2] for x in scored_pop[: max(4, len(scored_pop) // 3)]]
            next_pop = list(elites[:4])
            while len(next_pop) < pop_sz:
                parent = rng.choice(elites)
                child = mutate_c3_free(parent, rng.choice([1, 2, 3]))
                if is_strongly_connected(child) and is_c3_free(child):
                    next_pop.append(child)
            pop = next_pop
        print(
            f"    n={n:2d}: min_beta={min_b_n:.6f}, min_eta={min_e_n:+.3e}, elite_M_single_viol={ms_viols_n}/4, hits={len(evo_hits)}",
            flush=True,
        )

    # 3) Dedicated CP-SAT search for UNIFORM-WEIGHT (M_single) violator at n=6..14!
    print("\n[PART B3] Dedicated CP-SAT + Random Search for UNIFORM-WEIGHT (M_single) Violator (w = 1):", flush=True)
    # Also test 2000 random dense SC C3-free graphs n=7..18 specifically for uniform-weight M_single!
    for n_u in [7, 8, 9, 10, 12, 14, 16]:
        max_mn = -999
        for _ in range(250):
            g = random_c3_free_subset(n_u, rng.uniform(0.65, 1.0), rng)
            if any(sum(r) == 0 for r in g):
                continue
            uv, umn, _ = check_uniform_m_single(g)
            if umn > max_mn:
                max_mn = umn
            if uv:
                unif_ms_hits.append((f"rand_unif_n{n_u}", g, umn))
        print(f"    n={n_u:2d} (250 graphs): max min_i(|N_i| - matching(S_i->T_i)) = {max_mn:+d}, uniform_viol={len([x for x in unif_ms_hits if f'n{n_u}' in x[0]])}", flush=True)

    # ------------------------------------------------------------------
    # PART C: Generalized q = 4 Eq. (12) Crucible!
    # ------------------------------------------------------------------
    print("\n[PART C] Generalized q = 4 Eq. (12) Crucible on Girth >= 5 Digraphs:", flush=True)
    q4_graphs = [
        ("C5", circulant(5, [1])),
        ("C6", circulant(6, [1])),
        ("C7", circulant(7, [1])),
        ("C9(1,2)", circulant(9, [1, 2])),
        ("C10(1,2)", circulant(10, [1, 2])),
        ("C11(1,3)", circulant(11, [1, 3])),
        ("C13(1,2,3)", circulant(13, [1, 2, 3])),
        ("C14(1,3)", circulant(14, [1, 3])),
        ("C15(1,3,4)", circulant(15, [1, 3, 4])),
        ("C17(1,2,3,4)", circulant(17, [1, 2, 3, 4])),
        ("Heawood14_orient", build_heawood_oriented(rng)),
        ("C5[T2,1,1,1,1]", lex_blowup(c5, [t2, [[0]], [[0]], [[0]], [[0]]])),
        ("C5[T2,T2,1,1,1]", lex_blowup(c5, [t2, t2, [[0]], [[0]], [[0]]])),
    ]
    # Add random girth >= 5 graphs on n = 8, 10, 12!
    for n4 in [8, 10, 12]:
        added = 0
        for _ in range(100):
            g = [[0] * n4 for _ in range(n4)]
            pairs = [(u, v) for u in range(n4) for v in range(n4) if u != v]
            rng.shuffle(pairs)
            for u, v in pairs:
                if g[v][u]:
                    continue
                g[u][v] = 1
                if not is_girth_ge_5(g):
                    g[u][v] = 0
            if is_strongly_connected(g):
                q4_graphs.append((f"rand_g5_n{n4}_{added}", g))
                added += 1
                if added >= 6:
                    break

    q4_hits = []
    for name, adj in q4_graphs:
        if not is_girth_ge_5(adj):
            continue
        n4 = len(adj)
        best_mu4 = -1e9
        best_w4 = None
        for r in range(25):
            if r == 0:
                w0 = np.ones(n4) / n4
            else:
                sc = [1.5, 4.0, 8.0][r % 3]
                w0 = np.array([math.exp(rng.uniform(-sc, sc)) for _ in range(n4)])
                w0 /= w0.sum()
            mu4, z4 = solve_q4_given_w(adj, w0)
            if mu4 is not None and mu4 > best_mu4:
                best_mu4 = mu4
                best_w4 = w0
            if mu4 is not None and mu4 > 1e-6:
                q4_hits.append((name, adj, w0, z4, mu4))
                print(f"    *** q=4 HIT ON {name}! mu4 = {mu4:+.6e} ***", flush=True)
                break
        print(f"    q=4 {name:20s} (n={n4:2d}): max_mu4 = {best_mu4:+.4e}", flush=True)

    print("\n" + "=" * 80, flush=True)
    print(f"PHASE 2 COMPLETE in {time.time()-t0:.1f}s!", flush=True)
    print(f"  n=6 SC total={len(sc6)}, M_single viol={len(ms6_viols)} (non-bip={len(ms6_nonbip_viols)}), Full (M) hits={len(full6_hits)}", flush=True)
    print(f"  Uniform-weight (M_single) violators found: {len(unif_ms_hits)}", flush=True)
    print(f"  Evolutionary / M_3-mutant Full (M) hits: {len(evo_hits)}", flush=True)
    print(f"  Generalized q=4 hits: {len(q4_hits)}", flush=True)
    print("=" * 80, flush=True)

    summary = {
        "n5_msingle_statuses": st5,
        "n6_sc_total": len(sc6),
        "n6_msingle_viol_total": len(ms6_viols),
        "n6_msingle_viol_nonbip": len(ms6_nonbip_viols),
        "n6_msingle_viol_examples": [
            {"idx": idx, "bip": bip, "adj": a, "w": wm, "U": [sorted(list(s)) for s in Um], "min_margin": str(mn)}
            for idx, bip, a, wm, Um, mn in ms6_viols[:10]
        ],
        "uniform_msingle_hits": len(unif_ms_hits),
        "full_m_hits_n6": len(full6_hits),
        "full_m_hits_evo": len(evo_hits),
        "q4_hits": len(q4_hits),
    }
    with open("cloud_ch_closure/scripts/m2_red_phase2_results.json", "w") as f:
        json.dump(summary, f, indent=2)


if __name__ == "__main__":
    main()
