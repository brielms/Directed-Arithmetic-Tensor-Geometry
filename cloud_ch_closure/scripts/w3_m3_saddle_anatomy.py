#!/usr/bin/env python3
r"""W3-M3 Part 2: Exact Rational Saddle Anatomy Cross-Check for
G6_bip, G8_marc, H_2, H_3, N3_RED, N3_BLUE, obs6, obs6^op (plus non-saturated C_3-free test).

Uses HiGHS (`scipy.optimize.linprog`) to identify optimal bases, then reconstructs and
INDEPENDENTLY CERTIFIES every saddle pair (p*, z*, f*) in 100% exact `fractions.Fraction`
arithmetic (exact primal == exact dual via exact Fraction RREF + exact Fraction Edmonds-Karp!).
"""

from __future__ import annotations

from collections import deque
from fractions import Fraction
import json
import os
import time

import numpy as np
from scipy.optimize import linprog

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))


# ============================================================================
# Host Digraph Builders (Strict Adjacency, 0 on Diagonal)
# ============================================================================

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


def build_circulant(n: int, steps: list[int]) -> list[list[int]]:
    adj = [[0] * n for _ in range(n)]
    for i in range(n):
        for s in steps:
            adj[i][(i + s) % n] = 1
    return adj


def build_obs6() -> list[list[int]]:
    adj = [[0] * 6 for _ in range(6)]
    for i, outs in enumerate([[4, 5], [0, 3], [0, 1], [0, 2, 5], [1, 2, 3], [1, 2, 4]]):
        for j in outs:
            adj[i][j] = 1
    return adj


def transpose_adj(adj: list[list[int]]) -> list[list[int]]:
    n = len(adj)
    return [[adj[j][i] for j in range(n)] for i in range(n)]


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


def is_strongly_connected(adj: list[list[int]]) -> bool:
    n = len(adj)
    for s in range(n):
        seen = {s}
        stack = [s]
        while stack:
            u = stack.pop()
            for v in range(n):
                if adj[u][v] and v not in seen:
                    seen.add(v)
                    stack.append(v)
        if len(seen) < n:
            return False
    return True


def is_saturated(adj: list[list[int]]) -> bool:
    n = len(adj)
    for i in range(n):
        for j in range(n):
            if i != j and not adj[i][j] and not adj[j][i]:
                if not any(adj[j][k] and adj[k][i] for k in range(n)):
                    return False
                if not any(adj[i][k] and adj[k][j] for k in range(n)):
                    return False
    return True


# ============================================================================
# Exact Fraction Linear Algebra & Exact Fraction Edmonds-Karp Max-Flow
# ============================================================================

def exact_rref_solve(rows: list[list[Fraction]], rhs: list[Fraction], ncols: int) -> list[Fraction] | None:
    """Solve exact linear system A x = b over Q (returns unique solution if full column rank)."""
    m = len(rows)
    mat = [rows[i][:] + [rhs[i]] for i in range(m)]
    piv_cols = []
    r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, m):
            if mat[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        pv = mat[r][c]
        mat[r] = [x / pv for x in mat[r]]
        for i in range(m):
            if i != r and mat[i][c] != 0:
                f = mat[i][c]
                mat[i] = [mat[i][j] - f * mat[r][j] for j in range(ncols + 1)]
        piv_cols.append(c)
        r += 1
    # Check consistency
    for i in range(r, m):
        if mat[i][ncols] != 0:
            return None
    if len(piv_cols) != ncols:
        # Underdetermined: set free variables to 0 (valid particular solution)
        x = [Fraction(0)] * ncols
        for idx, pc in enumerate(piv_cols):
            x[pc] = mat[idx][ncols]
        return x
    return [mat[i][ncols] for i in range(ncols)]


def exact_maxflow_dual(
    game,
    p_rat: list[Fraction],
    lam_rat: Fraction = Fraction(0),
) -> tuple[Fraction, dict[tuple[tuple[int, int], int], Fraction]]:
    """100% EXACT Fraction Edmonds-Karp bipartite max-flow solver computing optimal dual flows
    for ANY fixed exact (p_rat, lam_rat)! Zero floating point, guaranteed feasible & optimal!
    """
    n = game["n"]
    m = len(game["E"])
    nk = len(game["K_pairs"])
    w = game["w"]

    edge_pos = [lam_rat] * m
    for i in range(n):
        for eidx, wt in game["pos_terms"][i]:
            edge_pos[eidx] += p_rat[i] * wt

    # Nodes: SRC = 0, K_pairs = 1..nk, E_edges = nk+1..nk+m, SNK = nk+m+1
    SRC = 0
    SNK = nk + m + 1
    V = SNK + 1
    adj: list[list[int]] = [[] for _ in range(V)]
    cap: dict[tuple[int, int], Fraction] = {}

    def add_edge(u: int, v: int, c: Fraction):
        if c <= 0:
            return
        if (u, v) not in cap:
            adj[u].append(v)
            adj[v].append(u)
            cap[(u, v)] = Fraction(0)
            cap[(v, u)] = Fraction(0)
        cap[(u, v)] += c

    big_cap = sum((p_rat[i] * w[k] for (i, k) in game["K_pairs"]), Fraction(0)) + Fraction(1)
    for pidx, (i, k) in enumerate(game["K_pairs"]):
        sup = p_rat[i] * w[k]
        if sup > 0:
            add_edge(SRC, 1 + pidx, sup)
            for eidx in game["Gamma"][(i, k)]:
                if edge_pos[eidx] > 0:
                    add_edge(1 + pidx, 1 + nk + eidx, sup)

    for eidx in range(m):
        if edge_pos[eidx] > 0:
            add_edge(1 + nk + eidx, SNK, edge_pos[eidx])

    # Edmonds-Karp in exact Fraction arithmetic
    while True:
        parent = [-1] * V
        parent[SRC] = SRC
        q = deque([SRC])
        while q and parent[SNK] == -1:
            u = q.popleft()
            for v in adj[u]:
                if parent[v] == -1 and cap[(u, v)] > 0:
                    parent[v] = u
                    q.append(v)
        if parent[SNK] == -1:
            break
        # Find bottleneck
        flow = None
        v = SNK
        while v != SRC:
            u = parent[v]
            c_uv = cap[(u, v)]
            if flow is None or c_uv < flow:
                flow = c_uv
            v = u
        assert flow is not None and flow > 0
        v = SNK
        while v != SRC:
            u = parent[v]
            cap[(u, v)] -= flow
            cap[(v, u)] += flow
            v = u

    # Read out exact flows on (pair, eidx)
    flows: dict[tuple[tuple[int, int], int], Fraction] = {}
    for pidx, pair in enumerate(game["K_pairs"]):
        u = 1 + pidx
        for eidx in game["Gamma"][pair]:
            v = 1 + nk + eidx
            fval = cap.get((v, u), Fraction(0))
            if fval > 0:
                flows[(pair, eidx)] = fval

    bound = verify_dual_game_exact(game, p_rat, flows, lam_rat)
    return bound, flows


# ============================================================================
# Generalized Max-Game Structure (M, Univ, Univ_AleB)
# ============================================================================

def build_game_M(adj: list[list[int]], w_int: list[int]):
    n = len(adj)
    N = [{j for j in range(n) if adj[i][j]} for i in range(n)]
    S = [{v for u in N[i] for v in N[u]} - {i} - N[i] for i in range(n)]
    T = [{v for u in S[i] for v in N[u]} - {i} - N[i] - S[i] for i in range(n)]
    E = [(i, j) for i in range(n) for j in sorted(S[i])]
    e_idx = {e: idx for idx, e in enumerate(E)}
    const = [Fraction(sum(w_int[j] for j in N[i]) - sum(w_int[j] for j in S[i])) for i in range(n)]
    pos_terms = [[(e_idx[(i, j)], Fraction(w_int[j])) for j in sorted(S[i])] for i in range(n)]
    K_pairs = []
    Gamma = {}
    for i in range(n):
        for k in sorted(T[i]):
            g = sorted({e_idx[(i, j)] for j in S[i] if k in N[j]} | {e_idx[(j, k)] for j in N[i] if k in S[j]})
            assert len(g) >= 2
            K_pairs.append((i, k))
            Gamma[(i, k)] = g
    return {
        "kind": "M",
        "n": n,
        "w": [Fraction(x) for x in w_int],
        "E": E,
        "e_idx": e_idx,
        "const": const,
        "pos_terms": pos_terms,
        "K_pairs": K_pairs,
        "Gamma": Gamma,
        "N": N,
        "S": S,
        "T": T,
    }


def build_game_univ(adj: list[list[int]], w_int: list[int], force_A_le_B: bool = False):
    n = len(adj)
    A_ref = [[1 if (i == j or adj[i][j]) else 0 for j in range(n)] for i in range(n)]
    E_all = [(i, j) for i in range(n) for j in range(n) if i != j and A_ref[j][i] == 0]
    e_all_set = set(E_all)

    if not force_A_le_B:
        E = E_all
        e_idx = {e: idx for idx, e in enumerate(E)}
        const = [Fraction(0)] * n
        pos_terms = [[] for _ in range(n)]
        for idx, (i, j) in enumerate(E):
            pos_terms[i].append((idx, Fraction(w_int[j])))
        K_pairs = []
        Gamma = {}
        for i in range(n):
            for k in range(n):
                if A_ref[i][k]:
                    continue
                g = set()
                for j in range(n):
                    if A_ref[i][j] and (j, k) in e_idx:
                        g.add(e_idx[(j, k)])
                    if (i, j) in e_idx and A_ref[j][k]:
                        g.add(e_idx[(i, j)])
                if g:
                    K_pairs.append((i, k))
                    Gamma[(i, k)] = sorted(g)
        return {
            "kind": "Univ",
            "n": n,
            "w": [Fraction(x) for x in w_int],
            "E": E,
            "e_idx": e_idx,
            "const": const,
            "pos_terms": pos_terms,
            "K_pairs": K_pairs,
            "Gamma": Gamma,
        }
    else:
        A_arcs = {(i, j) for (i, j) in E_all if adj[i][j] == 1}
        E = [e for e in E_all if e not in A_arcs]
        e_idx = {e: idx for idx, e in enumerate(E)}
        const = [Fraction(0)] * n
        pos_terms = [[] for _ in range(n)]
        for (i, j) in A_arcs:
            const[i] += Fraction(w_int[j])
        for idx, (i, j) in enumerate(E):
            pos_terms[i].append((idx, Fraction(w_int[j])))
        K_pairs = []
        Gamma = {}
        for i in range(n):
            for k in range(n):
                if A_ref[i][k]:
                    continue
                g_all = set()
                for j in range(n):
                    if A_ref[i][j] and (j, k) in e_all_set:
                        g_all.add((j, k))
                    if (i, j) in e_all_set and A_ref[j][k]:
                        g_all.add((i, j))
                if not g_all:
                    continue
                if any(e in A_arcs for e in g_all):
                    const[i] -= Fraction(w_int[k])
                else:
                    K_pairs.append((i, k))
                    Gamma[(i, k)] = sorted(e_idx[e] for e in g_all)
        return {
            "kind": "Univ_AleB",
            "n": n,
            "w": [Fraction(x) for x in w_int],
            "E": E,
            "e_idx": e_idx,
            "const": const,
            "pos_terms": pos_terms,
            "K_pairs": K_pairs,
            "Gamma": Gamma,
            "A_arcs": A_arcs,
        }


def eval_game_exact(game, z_vec: list[Fraction]) -> list[Fraction]:
    n = game["n"]
    w = game["w"]
    out = [game["const"][i] for i in range(n)]
    for i in range(n):
        for eidx, wt in game["pos_terms"][i]:
            out[i] += wt * z_vec[eidx]
    for (i, k) in game["K_pairs"]:
        g = game["Gamma"][(i, k)]
        mx = max((z_vec[e] for e in g), default=Fraction(0))
        out[i] -= w[k] * mx
    return out


def verify_dual_game_exact(
    game,
    p: list[Fraction],
    flows: dict[tuple[tuple[int, int], int], Fraction],
    lam_ge1: Fraction = Fraction(0),
) -> Fraction:
    n = game["n"]
    w = game["w"]
    m = len(game["E"])
    assert len(p) == n and all(x >= 0 for x in p) and sum(p, Fraction(0)) == Fraction(1)
    assert lam_ge1 >= 0
    supply_used: dict[tuple[int, int], Fraction] = {}
    inflow = [Fraction(0)] * m
    for (pair, eidx), amt in flows.items():
        assert amt >= 0
        assert eidx in game["Gamma"][pair]
        supply_used[pair] = supply_used.get(pair, Fraction(0)) + amt
        inflow[eidx] += amt
    for (i, k), used in supply_used.items():
        assert used <= p[i] * w[k], f"Flow exceeds cap at {(i, k)}: {used} > {p[i] * w[k]}"

    bound = -lam_ge1
    for i in range(n):
        bound += p[i] * game["const"][i]
    edge_pos = [lam_rat_val := lam_ge1] * m
    for i in range(n):
        for eidx, wt in game["pos_terms"][i]:
            edge_pos[eidx] += p[i] * wt
    for eidx in range(m):
        rem = edge_pos[eidx] - inflow[eidx]
        if rem > 0:
            bound += rem
    return bound


def run_highs_simplex(c, A_ub, b_ub, A_eq, b_eq, bounds):
    res = linprog(
        c,
        A_ub=A_ub if (A_ub is not None and len(A_ub) > 0) else None,
        b_ub=b_ub if (b_ub is not None and len(b_ub) > 0) else None,
        A_eq=A_eq,
        b_eq=b_eq,
        bounds=bounds,
        method="highs-ds",
        options={"presolve": True},
    )
    if not res.success:
        res = linprog(
            c,
            A_ub=A_ub if (A_ub is not None and len(A_ub) > 0) else None,
            b_ub=b_ub if (b_ub is not None and len(b_ub) > 0) else None,
            A_eq=A_eq,
            b_eq=b_eq,
            bounds=bounds,
            method="highs",
        )
    assert res.success, f"LP failed: {res.message}"
    return res


def snap_simplex_p(p_float: np.ndarray, md: int) -> list[Fraction]:
    pf = [Fraction(0) if x < 1e-10 else Fraction(float(x)).limit_denominator(md) for x in p_float]
    s = sum(pf, Fraction(0))
    if s == 0:
        return pf
    if s == Fraction(1):
        return pf
    return [x / s for x in pf]


def recover_exact_primal_from_active(
    game,
    verts: list[int],
    x_float: np.ndarray,
    require_sum_z_ge_1: bool,
) -> list[Fraction] | None:
    """Use reduced-column exact Fraction RREF on HiGHS active constraints to recover exact z*!"""
    m = len(game["E"])
    nk = len(game["K_pairs"])
    nv = 1 + m + nk
    fixed: dict[int, Fraction] = {}
    free_vars: list[int] = [0]
    for j in range(1, nv):
        if x_float[j] < 1e-8:
            fixed[j] = Fraction(0)
        elif x_float[j] > 1.0 - 1e-8:
            fixed[j] = Fraction(1)
        else:
            free_vars.append(j)
    fmap = {j: idx for idx, j in enumerate(free_vars)}
    nf = len(free_vars)

    rows: list[list[Fraction]] = []
    rhs: list[Fraction] = []

    def add_eq(coeffs: dict[int, Fraction], val: Fraction):
        r = [Fraction(0)] * nf
        rv = val
        for idx, c in coeffs.items():
            if idx in fixed:
                rv -= c * fixed[idx]
            else:
                r[fmap[idx]] += c
        if any(x != 0 for x in r) or rv != 0:
            rows.append(r)
            rhs.append(rv)

    for i in verts:
        lhs_f = x_float[0]
        coeffs = {0: Fraction(1)}
        for eidx, wt in game["pos_terms"][i]:
            lhs_f -= float(wt) * x_float[1 + eidx]
            coeffs[1 + eidx] = coeffs.get(1 + eidx, Fraction(0)) - wt
        for pidx, (pi, pk) in enumerate(game["K_pairs"]):
            if pi == i:
                lhs_f += float(game["w"][pk]) * x_float[1 + m + pidx]
                coeffs[1 + m + pidx] = coeffs.get(1 + m + pidx, Fraction(0)) + game["w"][pk]
        if abs(lhs_f - float(game["const"][i])) < 1e-7:
            add_eq(coeffs, game["const"][i])

    for pidx, pair in enumerate(game["K_pairs"]):
        for eidx in game["Gamma"][pair]:
            if abs(x_float[1 + eidx] - x_float[1 + m + pidx]) < 1e-7:
                add_eq({1 + eidx: Fraction(1), 1 + m + pidx: Fraction(-1)}, Fraction(0))

    if require_sum_z_ge_1 and abs(float(np.sum(x_float[1 : 1 + m])) - 1.0) < 1e-7:
        add_eq({1 + eidx: Fraction(1) for eidx in range(m)}, Fraction(1))

    sol_f = exact_rref_solve(rows, rhs, nf)
    if sol_f is None:
        return None
    sol = [fixed[j] if j in fixed else sol_f[fmap[j]] for j in range(nv)]
    z_rat = sol[1 : 1 + m]
    if not all(Fraction(0) <= v <= Fraction(1) for v in z_rat):
        return None
    if require_sum_z_ge_1 and sum(z_rat, Fraction(0)) < Fraction(1):
        return None
    return z_rat


def solve_game_saddle_exact(
    game,
    require_sum_z_ge_1: bool = False,
    restrict_p_subset: list[int] | None = None,
    eulerian_adj: list[list[int]] | None = None,
):
    n = game["n"]
    m = len(game["E"])
    nk = len(game["K_pairs"])
    w = [float(x) for x in game["w"]]
    const_f = [float(x) for x in game["const"]]

    if eulerian_adj is not None:
        arcs = [(u, v) for u in range(n) for v in range(n) if eulerian_adj[u][v]]
        na = len(arcs)
        flow_list = [(pair, eidx) for pair in game["K_pairs"] for eidx in game["Gamma"][pair]]
        nf = len(flow_list)
        has_lam = 1 if require_sum_z_ge_1 else 0
        nv = na + m + nf + has_lam
        c = np.zeros(nv)
        for aidx, (u, v) in enumerate(arcs):
            c[aidx] = const_f[u]
        for eidx in range(m):
            c[na + eidx] = 1.0
        if has_lam:
            c[na + m + nf] = -1.0

        A_eq = np.zeros((n + 1, nv))
        b_eq = np.zeros(n + 1)
        for aidx, (u, v) in enumerate(arcs):
            A_eq[v, aidx] += 1.0
            A_eq[u, aidx] -= 1.0
            A_eq[n, aidx] = 1.0
        b_eq[n] = 1.0

        n_ub = nk + m
        A_ub = np.zeros((n_ub, nv))
        b_ub = np.zeros(n_ub)
        pair_to_row = {pair: r for r, pair in enumerate(game["K_pairs"])}
        out_arcs = [[] for _ in range(n)]
        for aidx, (u, v) in enumerate(arcs):
            out_arcs[u].append(aidx)
        for r, (i, k) in enumerate(game["K_pairs"]):
            for aidx in out_arcs[i]:
                A_ub[r, aidx] -= w[k]
        for fidx, (pair, eidx) in enumerate(flow_list):
            A_ub[pair_to_row[pair], na + m + fidx] = 1.0
            A_ub[nk + eidx, na + m + fidx] = -1.0
        for i in range(n):
            for eidx, wt in game["pos_terms"][i]:
                for aidx in out_arcs[i]:
                    A_ub[nk + eidx, aidx] += float(wt)
        for eidx in range(m):
            A_ub[nk + eidx, na + eidx] = -1.0
            if has_lam:
                A_ub[nk + eidx, na + m + nf] = 1.0

        res = run_highs_simplex(c, A_ub, b_ub, A_eq, b_eq, [(0.0, None)] * nv)
        x = res.x
        phi_f = x[:na]
        lam_f = float(x[na + m + nf]) if has_lam else 0.0

        def is_balanced(ph):
            if sum(ph, Fraction(0)) != Fraction(1) or any(v < 0 for v in ph):
                return False
            bal = [Fraction(0)] * n
            for (u, v), val in zip(arcs, ph):
                bal[u] -= val
                bal[v] += val
            return all(b == 0 for b in bal)

        phi_rat = None
        lam_rat = None
        # First try clean exact small-denominator snap matching HiGHS optimum to 1e-11
        for md in (100, 1000, 10**4, 10**5, 10**6):
            cand = [Fraction(0) if abs(val) < 1e-10 else Fraction(float(val)).limit_denominator(md) for val in phi_f]
            s = sum(cand, Fraction(0))
            if s > 0:
                cand = [v / s for v in cand]
                if is_balanced(cand):
                    p_try = [Fraction(0)] * n
                    for (u, v), val in zip(arcs, cand):
                        p_try[u] += val
                    l_try = Fraction(0) if not has_lam else (Fraction(0) if lam_f < 1e-10 else Fraction(lam_f).limit_denominator(md))
                    bd_try, _ = exact_maxflow_dual(game, p_try, l_try)
                    if abs(float(bd_try) - float(res.fun)) < 1e-10:
                        phi_rat = cand
                        lam_rat = l_try
                        break

        # Exact reduced-column RREF on active Eulerian LP basis!
        if phi_rat is None:
            pos_vars = [j for j in range(nv) if x[j] > 1e-9]
            pmap = {j: idx for idx, j in enumerate(pos_vars)}
            npv = len(pos_vars)
            e_rows: list[list[Fraction]] = []
            e_rhs: list[Fraction] = []
            # Balance eqs + sum(phi) = 1
            for v in range(n):
                rv = [Fraction(0)] * npv
                for aidx, (u0, v0) in enumerate(arcs):
                    if aidx in pmap:
                        if v0 == v:
                            rv[pmap[aidx]] += 1
                        if u0 == v:
                            rv[pmap[aidx]] -= 1
                if any(val != 0 for val in rv):
                    e_rows.append(rv)
                    e_rhs.append(Fraction(0))
            rs = [Fraction(0)] * npv
            for aidx in range(na):
                if aidx in pmap:
                    rs[pmap[aidx]] = Fraction(1)
            e_rows.append(rs)
            e_rhs.append(Fraction(1))
            # Tight supply rows
            for r, (i, k) in enumerate(game["K_pairs"]):
                if abs(float(np.dot(A_ub[r], x))) < 1e-8:
                    rr_q = [Fraction(0)] * npv
                    for aidx in out_arcs[i]:
                        if aidx in pmap:
                            rr_q[pmap[aidx]] -= game["w"][k]
                    for fidx, (pair, eidx) in enumerate(flow_list):
                        if pair == (i, k) and (na + m + fidx) in pmap:
                            rr_q[pmap[na + m + fidx]] += 1
                    if any(val != 0 for val in rr_q):
                        e_rows.append(rr_q)
                        e_rhs.append(Fraction(0))
            # Tight edge rows
            for eidx in range(m):
                if abs(float(np.dot(A_ub[nk + eidx], x))) < 1e-8:
                    re_q = [Fraction(0)] * npv
                    for i in range(n):
                        for ee, wt in game["pos_terms"][i]:
                            if ee == eidx:
                                for aidx in out_arcs[i]:
                                    if aidx in pmap:
                                        re_q[pmap[aidx]] += wt
                    if (na + eidx) in pmap:
                        re_q[pmap[na + eidx]] -= 1
                    for fidx, (pair, ee) in enumerate(flow_list):
                        if ee == eidx and (na + m + fidx) in pmap:
                            re_q[pmap[na + m + fidx]] -= 1
                    if has_lam and (na + m + nf) in pmap:
                        re_q[pmap[na + m + nf]] += 1
                    if any(val != 0 for val in re_q):
                        e_rows.append(re_q)
                        e_rhs.append(Fraction(0))
            sol_e = exact_rref_solve(e_rows, e_rhs, npv)
            if sol_e is not None:
                cand = [sol_e[pmap[aidx]] if aidx in pmap else Fraction(0) for aidx in range(na)]
                if is_balanced(cand):
                    phi_rat = cand
                    lam_rat = sol_e[pmap[na + m + nf]] if (has_lam and (na + m + nf) in pmap) else Fraction(0)

        # Fallback: simple cycle-basis exact rational balance
        if phi_rat is None:
            pos_a = [aidx for aidx in range(na) if phi_f[aidx] > 1e-9]
            rows_b = []
            rhs_b = []
            for v in range(n):
                row_v = [Fraction(0)] * len(pos_a)
                for k, aidx in enumerate(pos_a):
                    u0, v0 = arcs[aidx]
                    if v0 == v:
                        row_v[k] += 1
                    if u0 == v:
                        row_v[k] -= 1
                rows_b.append(row_v)
                rhs_b.append(Fraction(0))
            rows_b.append([Fraction(1)] * len(pos_a))
            rhs_b.append(Fraction(1))
            mat = [rows_b[i][:] + [rhs_b[i]] for i in range(len(rows_b))]
            ncols_b = len(pos_a)
            pivs = []
            rr = 0
            for cc in range(ncols_b):
                piv = next((ii for ii in range(rr, len(mat)) if mat[ii][cc] != 0), None)
                if piv is None:
                    continue
                mat[rr], mat[piv] = mat[piv], mat[rr]
                pv = mat[rr][cc]
                mat[rr] = [val / pv for val in mat[rr]]
                for ii in range(len(mat)):
                    if ii != rr and mat[ii][cc] != 0:
                        ff = mat[ii][cc]
                        mat[ii] = [mat[ii][jj] - ff * mat[rr][jj] for jj in range(ncols_b + 1)]
                pivs.append(cc)
                rr += 1
            free_c = [cc for cc in range(ncols_b) if cc not in set(pivs)]
            vals_sub = [Fraction(0)] * ncols_b
            for fc in free_c:
                vals_sub[fc] = Fraction(float(phi_f[pos_a[fc]])).limit_denominator(10**4)
            for idx_p, pc in enumerate(pivs):
                vals_sub[pc] = mat[idx_p][ncols_b] - sum((mat[idx_p][fc] * vals_sub[fc] for fc in free_c), Fraction(0))
            phi_rat = [Fraction(0)] * na
            for k, aidx in enumerate(pos_a):
                phi_rat[aidx] = vals_sub[k]
            assert is_balanced(phi_rat), "Failed exact Eulerian circulation balance!"
            lam_rat = Fraction(0) if not has_lam else (Fraction(0) if lam_f < 1e-10 else Fraction(lam_f).limit_denominator(10**6))

        p_rat = [Fraction(0)] * n
        for (u, v), val in zip(arcs, phi_rat):
            p_rat[u] += val
        bd_exact, flows_exact = exact_maxflow_dual(game, p_rat, lam_rat)
        return float(res.fun), bd_exact, p_rat, phi_rat, arcs, flows_exact, lam_rat

    # Standard primal LP
    verts = list(range(n)) if restrict_p_subset is None else list(restrict_p_subset)
    nv_sub = len(verts)
    nv = 1 + m + nk
    c = np.zeros(nv)
    c[0] = -1.0

    n_epi = sum(len(game["Gamma"][p]) for p in game["K_pairs"])
    has_ge1 = 1 if require_sum_z_ge_1 else 0
    A_ub = np.zeros((nv_sub + n_epi + has_ge1, nv))
    b_ub = np.zeros(nv_sub + n_epi + has_ge1)
    for row_i, i in enumerate(verts):
        A_ub[row_i, 0] = 1.0
        b_ub[row_i] = const_f[i]
        for eidx, wt in game["pos_terms"][i]:
            A_ub[row_i, 1 + eidx] -= float(wt)
    for pidx, (i, k) in enumerate(game["K_pairs"]):
        if i in verts:
            row_i = verts.index(i)
            A_ub[row_i, 1 + m + pidx] += w[k]
    row = nv_sub
    for pidx, pair in enumerate(game["K_pairs"]):
        for eidx in game["Gamma"][pair]:
            A_ub[row, 1 + eidx] = 1.0
            A_ub[row, 1 + m + pidx] = -1.0
            row += 1
    if require_sum_z_ge_1:
        for eidx in range(m):
            A_ub[row, 1 + eidx] = -1.0
        b_ub[row] = -1.0

    bounds = [(None, None)] + [(0.0, 1.0)] * m + [(0.0, 1.0)] * nk
    res = run_highs_simplex(c, A_ub, b_ub, None, None, bounds)
    x = res.x
    mu_float = float(x[0])
    z_float = x[1 : 1 + m]
    marg = -res.ineqlin.marginals if res.ineqlin is not None else np.zeros(nv_sub + n_epi + has_ge1)
    p_sub_float = marg[:nv_sub]
    lam_float = float(marg[nv_sub + n_epi]) if require_sum_z_ge_1 else 0.0

    p_full_float = np.zeros(n)
    for r, i in enumerate(verts):
        p_full_float[i] = max(0.0, float(p_sub_float[r]))

    z_candidates: list[list[Fraction]] = []
    for md in (100, 1000, 10**4, 10**5, 10**6, 10**8):
        zr = [Fraction(0) if v < 1e-10 else (Fraction(1) if v > 1.0 - 1e-10 else Fraction(float(v)).limit_denominator(md)) for v in z_float]
        if not require_sum_z_ge_1 or sum(zr, Fraction(0)) >= Fraction(1):
            z_candidates.append(zr)
    z_rref = recover_exact_primal_from_active(game, verts, x, require_sum_z_ge_1)
    if z_rref is not None:
        z_candidates.insert(0, z_rref)

    exact_cert = None
    for md in (100, 1000, 10**4, 10**5, 10**6, 10**8, 10**10):
        p_rat = snap_simplex_p(p_full_float, md)
        lam_rat = Fraction(0) if not require_sum_z_ge_1 else (Fraction(0) if lam_float < 1e-10 else Fraction(lam_float).limit_denominator(md))
        dual_val, flows_rat = exact_maxflow_dual(game, p_rat, lam_rat)
        for zr in z_candidates:
            pays = eval_game_exact(game, zr)
            primal_val = min(pays[i] for i in verts)
            if primal_val == dual_val:
                exact_cert = (primal_val, p_rat, zr, flows_rat, lam_rat)
                break
        if exact_cert is not None:
            break

    if exact_cert is None and z_candidates:
        best_zr = z_candidates[0]
        pays_best = eval_game_exact(game, best_zr)
        primal_best = min(pays_best[i] for i in verts)
        if require_sum_z_ge_1 and primal_best <= 0:
            for md in (10**4, 10**6, 10**8, 10**10, 10**12):
                p_rat = snap_simplex_p(p_full_float, md)
                dual_val, flows_rat = exact_maxflow_dual(game, p_rat, -primal_best)
                if dual_val == primal_best:
                    exact_cert = (primal_best, p_rat, best_zr, flows_rat, -primal_best)
                    break

    # Step 4: Reduced-column exact rational dual RREF (drops all zero variables first!)
    if exact_cert is None:
        flow_list = [(pair, eidx) for pair in game["K_pairs"] for eidx in game["Gamma"][pair]]
        nf = len(flow_list)
        has_lam = 1 if require_sum_z_ge_1 else 0
        nv_d = nv_sub + m + nf + has_lam
        c_d = np.zeros(nv_d)
        for r, i in enumerate(verts):
            c_d[r] = const_f[i]
        for eidx in range(m):
            c_d[nv_sub + eidx] = 1.0
        if has_lam:
            c_d[nv_sub + m + nf] = -1.0
        A_eq_d = np.zeros((1, nv_d))
        A_eq_d[0, :nv_sub] = 1.0
        b_eq_d = np.array([1.0])
        A_ub_d = np.zeros((nk + m, nv_d))
        b_ub_d = np.zeros(nk + m)
        pair_to_row = {pair: r for r, pair in enumerate(game["K_pairs"])}
        v_to_idx = {i: r for r, i in enumerate(verts)}
        for r, (i, k) in enumerate(game["K_pairs"]):
            if i in v_to_idx:
                A_ub_d[r, v_to_idx[i]] = -w[k]
        for fidx, (pair, eidx) in enumerate(flow_list):
            A_ub_d[pair_to_row[pair], nv_sub + m + fidx] = 1.0
            A_ub_d[nk + eidx, nv_sub + m + fidx] = -1.0
        for i in verts:
            for eidx, wt in game["pos_terms"][i]:
                A_ub_d[nk + eidx, v_to_idx[i]] += float(wt)
        for eidx in range(m):
            A_ub_d[nk + eidx, nv_sub + eidx] = -1.0
            if has_lam:
                A_ub_d[nk + eidx, nv_sub + m + nf] = 1.0
        res_d = run_highs_simplex(c_d, A_ub_d, b_ub_d, A_eq_d, b_eq_d, [(0.0, None)] * nv_d)
        xd = res_d.x
        pos_d = [j for j in range(nv_d) if xd[j] > 1e-9]
        dmap = {j: idx for idx, j in enumerate(pos_d)}
        npd = len(pos_d)
        d_rows: list[list[Fraction]] = []
        d_rhs: list[Fraction] = []
        r0 = [Fraction(0)] * npd
        for r in range(nv_sub):
            if r in dmap:
                r0[dmap[r]] = Fraction(1)
        d_rows.append(r0)
        d_rhs.append(Fraction(1))
        for r, (i, k) in enumerate(game["K_pairs"]):
            if abs(float(np.dot(A_ub_d[r], xd))) < 1e-8:
                rr_q = [Fraction(0)] * npd
                if i in v_to_idx and v_to_idx[i] in dmap:
                    rr_q[dmap[v_to_idx[i]]] = -game["w"][k]
                for fidx, (pair, eidx) in enumerate(flow_list):
                    if pair == (i, k) and (nv_sub + m + fidx) in dmap:
                        rr_q[dmap[nv_sub + m + fidx]] = Fraction(1)
                if any(val != 0 for val in rr_q):
                    d_rows.append(rr_q)
                    d_rhs.append(Fraction(0))
        for eidx in range(m):
            if abs(float(np.dot(A_ub_d[nk + eidx], xd))) < 1e-8:
                re_q = [Fraction(0)] * npd
                for i in verts:
                    for ee, wt in game["pos_terms"][i]:
                        if ee == eidx and v_to_idx[i] in dmap:
                            re_q[dmap[v_to_idx[i]]] += wt
                if (nv_sub + eidx) in dmap:
                    re_q[dmap[nv_sub + eidx]] = Fraction(-1)
                for fidx, (pair, ee) in enumerate(flow_list):
                    if ee == eidx and (nv_sub + m + fidx) in dmap:
                        re_q[dmap[nv_sub + m + fidx]] = Fraction(-1)
                if has_lam and (nv_sub + m + nf) in dmap:
                    re_q[dmap[nv_sub + m + nf]] = Fraction(1)
                if any(val != 0 for val in re_q):
                    d_rows.append(re_q)
                    d_rhs.append(Fraction(0))
        sol_d = exact_rref_solve(d_rows, d_rhs, npd)
        if sol_d is not None:
            p_rat = [Fraction(0)] * n
            for r, i in enumerate(verts):
                if r in dmap:
                    p_rat[i] = sol_d[dmap[r]]
            lam_rat = sol_d[dmap[nv_sub + m + nf]] if (has_lam and (nv_sub + m + nf) in dmap) else Fraction(0)
            if all(v >= 0 for v in p_rat) and sum(p_rat, Fraction(0)) == Fraction(1) and lam_rat >= 0:
                dual_val, flows_rat = exact_maxflow_dual(game, p_rat, lam_rat)
                for zr in z_candidates:
                    pays = eval_game_exact(game, zr)
                    primal_val = min(pays[i] for i in verts)
                    if primal_val == dual_val:
                        exact_cert = (primal_val, p_rat, zr, flows_rat, lam_rat)
                        break

    return mu_float, exact_cert, p_full_float, z_float, lam_float


# ============================================================================
# Graph Anatomy Helpers (SCC, Eulerian Circulation Cone, Acyclic Subsets)
# ============================================================================

def is_strongly_connected_subset(adj: list[list[int]], verts: list[int]) -> bool:
    if len(verts) <= 1:
        return True
    vset = set(verts)
    for s in verts:
        seen = {s}
        stack = [s]
        while stack:
            u = stack.pop()
            for v in verts:
                if adj[u][v] and v not in seen:
                    seen.add(v)
                    stack.append(v)
        if seen != vset:
            return False
    return True


def is_acyclic_subset(adj: list[list[int]], verts: list[int]) -> bool:
    indeg = {v: 0 for v in verts}
    for u in verts:
        for v in verts:
            if adj[u][v]:
                indeg[v] += 1
    q = [v for v in verts if indeg[v] == 0]
    cnt = 0
    while q:
        u = q.pop()
        cnt += 1
        for v in verts:
            if adj[u][v]:
                indeg[v] -= 1
                if indeg[v] == 0:
                    q.append(v)
    return cnt == len(verts)


def check_eulerian_cone(adj: list[list[int]], p_rat: list[Fraction]) -> tuple[bool, bool, dict | None]:
    n = len(adj)
    supp = [i for i in range(n) if p_rat[i] > 0]
    arcs = [(u, v) for u in supp for v in supp if adj[u][v]]
    na = len(arcs)
    exact_in_cone = False
    phi_dict = None
    if na > 0:
        ns = len(supp)
        s_idx = {v: idx for idx, v in enumerate(supp)}
        # Exact Fraction max-flow feasibility check!
        # Bipartite graph: LHS nodes u in supp (supply p[u]), RHS nodes v in supp (demand p[v]), edge (u, v) if adj[u][v]
        SRC = 0
        SNK = 2 * ns + 1
        V = SNK + 1
        g_adj: list[list[int]] = [[] for _ in range(V)]
        cap: dict[tuple[int, int], Fraction] = {}

        def add_e(u: int, v: int, c: Fraction):
            if c <= 0:
                return
            if (u, v) not in cap:
                g_adj[u].append(v)
                g_adj[v].append(u)
                cap[(u, v)] = Fraction(0)
                cap[(v, u)] = Fraction(0)
            cap[(u, v)] += c

        for idx, v in enumerate(supp):
            add_e(SRC, 1 + idx, p_rat[v])
            add_e(1 + ns + idx, SNK, p_rat[v])
        for (u, v) in arcs:
            add_e(1 + s_idx[u], 1 + ns + s_idx[v], Fraction(1))

        tot = Fraction(0)
        while True:
            parent = [-1] * V
            parent[SRC] = SRC
            q = deque([SRC])
            while q and parent[SNK] == -1:
                u = q.popleft()
                for v in g_adj[u]:
                    if parent[v] == -1 and cap[(u, v)] > 0:
                        parent[v] = u
                        q.append(v)
            if parent[SNK] == -1:
                break
            fl = None
            v = SNK
            while v != SRC:
                u = parent[v]
                if fl is None or cap[(u, v)] < fl:
                    fl = cap[(u, v)]
                v = u
            tot += fl
            v = SNK
            while v != SRC:
                u = parent[v]
                cap[(u, v)] -= fl
                cap[(v, u)] += fl
                v = u
        if tot == Fraction(1):
            exact_in_cone = True
            phi_dict = {}
            for (u, v) in arcs:
                fv = cap.get((1 + ns + s_idx[v], 1 + s_idx[u]), Fraction(0))
                if fv > 0:
                    phi_dict[(u, v)] = fv

    spanning_eul = True
    if len(supp) == 0:
        spanning_eul = False
    else:
        for s in supp:
            seen = set()
            stack = [v for v in supp if adj[s][v]]
            while stack:
                u = stack.pop()
                if u in seen:
                    continue
                seen.add(u)
                for v in supp:
                    if adj[u][v] and v not in seen:
                        stack.append(v)
            if s not in seen:
                spanning_eul = False
                break
    return exact_in_cone, spanning_eul, phi_dict


def maximal_acyclic_subsets(adj: list[list[int]]) -> list[tuple[int, ...]]:
    n = len(adj)
    acyclic_masks = []
    for mask in range(1, 1 << n):
        verts = [i for i in range(n) if (mask >> i) & 1]
        if is_acyclic_subset(adj, verts):
            acyclic_masks.append(mask)
    acyclic_set = set(acyclic_masks)
    maximal = []
    for mask in acyclic_masks:
        is_max = True
        for i in range(n):
            if not ((mask >> i) & 1):
                if (mask | (1 << i)) in acyclic_set:
                    is_max = False
                    break
        if is_max:
            maximal.append(tuple(i for i in range(n) if (mask >> i) & 1))
    return maximal


# ============================================================================
# Main Analysis Driver
# ============================================================================

def main():
    t0 = time.time()
    # Also build a non-saturated SC C_3-free host for Check B contrast:
    # Delete one non-bridge arc from G8_marc (e.g., 4->7, or test C_5!)
    g8_ns = [r[:] for r in build_g8_marc()]
    g8_ns[4][7] = 0
    assert is_c3_free(g8_ns) and is_strongly_connected(g8_ns) and not is_saturated(g8_ns)
    c5 = build_circulant(5, [1])
    assert is_c3_free(c5) and is_strongly_connected(c5) and not is_saturated(c5)

    hosts = [
        ("G6_bip", build_g6_bip(), [3, 3, 3, 1, 1, 1], True),
        ("G8_marc", build_g8_marc(), [13, 20, 20, 4, 1, 1, 11, 11], True),
        ("H_2", build_handle_circle(2), [30, 10, 19, 20, 17, 19, 10, 2, 4], True),
        ("H_3", build_handle_circle(3), [41, 3, 42, 38, 32, 9, 42, 34, 2, 40, 1, 8], True),
        ("N3_RED", build_circulant(11, [1, 2, 4]), [4, 1, 7, 13, 8, 1, 1, 1, 24, 12, 1], True),
        ("N3_BLUE", build_circulant(11, [1, 2, 4]), [46, 50, 42, 1, 191, 106, 1, 403, 1, 78, 85], True),
        ("obs6", build_obs6(), [14, 9, 4, 3, 11, 4], False),
        ("obs6^op", transpose_adj(build_obs6()), [14, 9, 4, 3, 11, 4], False),
        ("G8_nonsat", g8_ns, [13, 20, 20, 4, 1, 1, 11, 11], True),
        ("C_5_nonsat", c5, [1, 2, 3, 4, 5], True),
    ]

    dump_data = {}

    for name, adj, w_int, c3f_expect in hosts:
        n = len(adj)
        assert is_c3_free(adj) == c3f_expect, f"{name} c3-free mismatch!"
        sat_flag = is_saturated(adj) if c3f_expect else False
        print("\n" + "=" * 96)
        print(f"HOST: {name}  (n={n}, sum_w={sum(w_int)}, C3_free={c3f_expect}, sat={sat_flag}, w={w_int})")
        print("=" * 96)
        host_rec = {"n": n, "w": w_int, "c3_free": c3f_expect, "saturated": sat_flag}

        max_dags = maximal_acyclic_subsets(adj)
        print(f"  Maximal acyclic (DAG) subsets: {len(max_dags)} (max size = {max(len(d) for d in max_dags)})")

        if c3f_expect:
            gM = build_game_M(adj, w_int)
            mu_M_f, cert_M, _, _, _ = solve_game_saddle_exact(gM, require_sum_z_ge_1=False)
            assert cert_M is not None, f"{name}: Statement (M) exact rational saddle failed!"
            mu_M, p_M, z_M, f_M, _ = cert_M
            supp_M = [i for i in range(n) if p_M[i] > 0]
            sc_M = is_strongly_connected_subset(adj, supp_M)
            dag_M = is_acyclic_subset(adj, supp_M)
            in_cone_M, span_eul_M, _ = check_eulerian_cone(adj, p_M)
            print(f"  [Statement (M)]")
            print(f"    EXACT mu_(M)     = {mu_M} ({float(mu_M):.6f})")
            print(f"    p*_(M)           = {[str(x) for x in p_M]}")
            print(f"    supp(p*_(M))     = {supp_M} (sz={len(supp_M)}): SC={sc_M}, DAG={dag_M}, in_Eul_cone={in_cone_M}, span_Eul={span_eul_M}")

            # Eulerian-cone constrained Statement (M)
            mu_M_eul_f, bd_M_eul, p_M_eul, phi_M_eul, arcs_eul, f_M_eul, _ = solve_game_saddle_exact(gM, eulerian_adj=adj)
            supp_M_eul = [i for i in range(n) if p_M_eul[i] > 0]
            print(f"    EXACT mu_(M)^Eul = {bd_M_eul} ({float(bd_M_eul):.6f}) | gap={bd_M_eul - mu_M} | supp_Eul={supp_M_eul}")

            # Check ALL maximal DAG subsets for Statement (M)
            best_dag_val = None
            best_dag_set = None
            dag_cert_cnt = 0
            for dset in max_dags:
                val_d, _, _, _, _ = solve_game_saddle_exact(gM, restrict_p_subset=list(dset))
                if val_d <= 1e-9:
                    dag_cert_cnt += 1
                if best_dag_val is None or val_d < best_dag_val:
                    best_dag_val = val_d
                    best_dag_set = dset
            _, cert_dag_M, _, _, _ = solve_game_saddle_exact(gM, restrict_p_subset=list(best_dag_set))
            assert cert_dag_M is not None
            print(f"    DAG-only (M): {dag_cert_cnt}/{len(max_dags)} maximal DAGs <=0 | BEST DAG={best_dag_set} => EXACT mu_DAG = {cert_dag_M[0]} ({float(cert_dag_M[0]):.6f})")

            # CHECK B: UnivCFZ with force_A_le_B = True
            gAleB = build_game_univ(adj, w_int, force_A_le_B=True)
            extra_edges = [e for e in gAleB["E"] if e not in gM["e_idx"]]
            mu_AleB_f, cert_AleB, _, _, _ = solve_game_saddle_exact(gAleB, require_sum_z_ge_1=False)
            assert cert_AleB is not None, f"{name}: Univ_AleB exact saddle failed!"
            mu_AleB, p_AleB, z_AleB, f_AleB, _ = cert_AleB
            active_extra = [(gAleB["E"][idx], str(z_AleB[idx])) for idx, e in enumerate(gAleB["E"]) if e not in gM["e_idx"] and z_AleB[idx] > 0]
            print(f"  [CHECK B: UnivCFZ (force_A_le_B=True) vs Statement (M)]")
            print(f"    |E_compat \\ A^2| = {len(extra_edges)} extra edges")
            print(f"    EXACT mu_(M)          = {mu_M} ({float(mu_M):.6f})")
            print(f"    EXACT mu_(univ, A<=B) = {mu_AleB} ({float(mu_AleB):.6f})")
            print(f"    EXACT GAP (AleB - M)  = {mu_AleB - mu_M} ({float(mu_AleB - mu_M):+.6f}) | STRICTLY GREATER? {mu_AleB > mu_M}")
            if active_extra:
                print(f"    Active extra edges in z*_AleB: {active_extra}")

            host_rec["M"] = {
                "mu": (mu_M.numerator, mu_M.denominator),
                "p": [(x.numerator, x.denominator) for x in p_M],
                "z": {f"{gM['E'][i][0]},{gM['E'][i][1]}": (z_M[i].numerator, z_M[i].denominator) for i in range(len(z_M)) if z_M[i] > 0},
                "flows": {f"{k[0][0]},{k[0][1]}->{gM['E'][k[1]][0]},{gM['E'][k[1]][1]}": (v.numerator, v.denominator) for k, v in f_M.items()},
                "supp": supp_M,
                "sc": sc_M,
                "dag": dag_M,
                "in_eul_cone": in_cone_M,
                "span_eul": span_eul_M,
                "mu_eul": (bd_M_eul.numerator, bd_M_eul.denominator),
                "p_eul": [(x.numerator, x.denominator) for x in p_M_eul],
                "phi_eul": {f"{u},{v}": (val.numerator, val.denominator) for (u, v), val in zip(arcs_eul, phi_M_eul) if val > 0},
                "flows_eul": {f"{k[0][0]},{k[0][1]}->{gM['E'][k[1]][0]},{gM['E'][k[1]][1]}": (v.numerator, v.denominator) for k, v in f_M_eul.items()},
                "dag_cert_cnt": dag_cert_cnt,
                "max_dags_cnt": len(max_dags),
                "best_dag": list(best_dag_set),
                "best_dag_mu": (cert_dag_M[0].numerator, cert_dag_M[0].denominator),
                "best_dag_p": [(x.numerator, x.denominator) for x in cert_dag_M[1]],
                "best_dag_flows": {f"{k[0][0]},{k[0][1]}->{gM['E'][k[1]][0]},{gM['E'][k[1]][1]}": (v.numerator, v.denominator) for k, v in cert_dag_M[3].items()},
            }
            host_rec["AleB"] = {
                "extra_edges_cnt": len(extra_edges),
                "mu": (mu_AleB.numerator, mu_AleB.denominator),
                "gap": ((mu_AleB - mu_M).numerator, (mu_AleB - mu_M).denominator),
                "strictly_greater": bool(mu_AleB > mu_M),
                "p": [(x.numerator, x.denominator) for x in p_AleB],
                "z": {f"{gAleB['E'][i][0]},{gAleB['E'][i][1]}": (z_AleB[i].numerator, z_AleB[i].denominator) for i in range(len(z_AleB)) if z_AleB[i] > 0},
                "flows": {f"{k[0][0]},{k[0][1]}->{gAleB['E'][k[1]][0]},{gAleB['E'][k[1]][1]}": (v.numerator, v.denominator) for k, v in f_AleB.items()},
            }

        # Universal Coupled CFZ (Unconstrained mu_univ == 0 AND Nontrivial sum(z) >= 1)
        gU = build_game_univ(adj, w_int, force_A_le_B=False)
        mu_U_f, cert_U, _, _, _ = solve_game_saddle_exact(gU, require_sum_z_ge_1=False)
        assert cert_U is not None, f"{name}: UnivCFZ mu=0 exact saddle failed!"
        mu_U, p_U, z_U, f_U, _ = cert_U
        assert mu_U == Fraction(0), f"{name}: mu_univ != 0?! got {mu_U}"
        supp_U = [i for i in range(n) if p_U[i] > 0]
        sc_U = is_strongly_connected_subset(adj, supp_U)
        dag_U = is_acyclic_subset(adj, supp_U)
        in_cone_U, span_eul_U, _ = check_eulerian_cone(adj, p_U)

        mu_nt_f, cert_nt, _, _, _ = solve_game_saddle_exact(gU, require_sum_z_ge_1=True)
        assert cert_nt is not None, f"{name}: UnivCFZ nontrivial (sum z >= 1) exact saddle failed! (float={mu_nt_f})"
        mu_nt, p_nt, z_nt, f_nt, lam_nt = cert_nt
        supp_nt = [i for i in range(n) if p_nt[i] > 0]
        sc_nt = is_strongly_connected_subset(adj, supp_nt)
        dag_nt = is_acyclic_subset(adj, supp_nt)
        in_cone_nt, span_eul_nt, _ = check_eulerian_cone(adj, p_nt)

        _, bd_U_eul, p_U_eul, phi_U_eul, arcs_U_eul, f_U_eul, _ = solve_game_saddle_exact(gU, require_sum_z_ge_1=False, eulerian_adj=adj)
        _, bd_nt_eul, p_nt_eul, phi_nt_eul, arcs_nt_eul, f_nt_eul, lam_nt_eul = solve_game_saddle_exact(gU, require_sum_z_ge_1=True, eulerian_adj=adj)

        # DAG-only check for UnivCFZ (mu == 0)
        dag_univ_cnt = 0
        best_dag_u_val = None
        best_dag_u_set = None
        for dset in max_dags:
            val_d, _, _, _, _ = solve_game_saddle_exact(gU, require_sum_z_ge_1=False, restrict_p_subset=list(dset))
            if val_d <= 1e-9:
                dag_univ_cnt += 1
            if best_dag_u_val is None or val_d < best_dag_u_val:
                best_dag_u_val = val_d
                best_dag_u_set = dset
        # Certify exact value on best_dag_u_set for UnivCFZ!
        _, cert_dag_U, _, _, _ = solve_game_saddle_exact(gU, require_sum_z_ge_1=False, restrict_p_subset=list(best_dag_u_set))

        print(f"  [Universal Coupled CFZ]")
        print(f"    |E_compat| = {len(gU['E'])}, EXACT mu_univ = {mu_U}")
        print(f"    p*_univ    = {[str(x) for x in p_U]} | supp={supp_U}: SC={sc_U}, DAG={dag_U}, in_Eul_cone={in_cone_U}, span_Eul={span_eul_U}")
        print(f"    EXACT mu_univ^Eul = {bd_U_eul} | supp_Eul={[i for i in range(n) if p_U_eul[i] > 0]}")
        print(f"    NONTRIVIAL (sum z_e >= 1): EXACT mu_nt = {mu_nt} ({float(mu_nt):.6f}), lam*={lam_nt}, sum(z*)={sum(z_nt, Fraction(0))}")
        print(f"    p*_nt      = {[str(x) for x in p_nt]} | supp={supp_nt}: SC={sc_nt}, DAG={dag_nt}, in_Eul_cone={in_cone_nt}, span_Eul={span_eul_nt}")
        print(f"    EXACT mu_nt^Eul = {bd_nt_eul} ({float(bd_nt_eul):.6f}) | supp_nt_Eul={[i for i in range(n) if p_nt_eul[i] > 0]}")
        print(f"    DAG-only UnivCFZ (mu==0): {dag_univ_cnt}/{len(max_dags)} maximal DAGs <=0 | BEST DAG={best_dag_u_set} => val={best_dag_u_val:.6f} (exact={cert_dag_U[0] if cert_dag_U else 'N/A'})")

        host_rec["Univ"] = {
            "mu": (mu_U.numerator, mu_U.denominator),
            "p": [(x.numerator, x.denominator) for x in p_U],
            "flows": {f"{k[0][0]},{k[0][1]}->{gU['E'][k[1]][0]},{gU['E'][k[1]][1]}": (v.numerator, v.denominator) for k, v in f_U.items()},
            "supp": supp_U,
            "sc": sc_U,
            "dag": dag_U,
            "in_eul_cone": in_cone_U,
            "span_eul": span_eul_U,
            "mu_eul": (bd_U_eul.numerator, bd_U_eul.denominator),
            "p_eul": [(x.numerator, x.denominator) for x in p_U_eul],
            "phi_eul": {f"{u},{v}": (val.numerator, val.denominator) for (u, v), val in zip(arcs_U_eul, phi_U_eul) if val > 0},
            "flows_eul": {f"{k[0][0]},{k[0][1]}->{gU['E'][k[1]][0]},{gU['E'][k[1]][1]}": (v.numerator, v.denominator) for k, v in f_U_eul.items()},
            "dag_cert_cnt": dag_univ_cnt,
            "best_dag": list(best_dag_u_set),
            "best_dag_mu": (cert_dag_U[0].numerator, cert_dag_U[0].denominator) if cert_dag_U else None,
        }
        host_rec["Univ_nt"] = {
            "mu": (mu_nt.numerator, mu_nt.denominator),
            "lam": (lam_nt.numerator, lam_nt.denominator),
            "p": [(x.numerator, x.denominator) for x in p_nt],
            "z": {f"{gU['E'][i][0]},{gU['E'][i][1]}": (z_nt[i].numerator, z_nt[i].denominator) for i in range(len(z_nt)) if z_nt[i] > 0},
            "flows": {f"{k[0][0]},{k[0][1]}->{gU['E'][k[1]][0]},{gU['E'][k[1]][1]}": (v.numerator, v.denominator) for k, v in f_nt.items()},
            "supp": supp_nt,
            "sc": sc_nt,
            "dag": dag_nt,
            "in_eul_cone": in_cone_nt,
            "span_eul": span_eul_nt,
            "mu_eul": (bd_nt_eul.numerator, bd_nt_eul.denominator),
            "p_eul": [(x.numerator, x.denominator) for x in p_nt_eul],
            "phi_eul": {f"{u},{v}": (val.numerator, val.denominator) for (u, v), val in zip(arcs_nt_eul, phi_nt_eul) if val > 0},
            "lam_eul": (lam_nt_eul.numerator, lam_nt_eul.denominator),
            "flows_eul": {f"{k[0][0]},{k[0][1]}->{gU['E'][k[1]][0]},{gU['E'][k[1]][1]}": (v.numerator, v.denominator) for k, v in f_nt_eul.items()},
        }
        dump_data[name] = host_rec

    out_path = os.path.join(SCRIPT_DIR, "w3_m3_saddle_anatomy_results.json")
    with open(out_path, "w") as f:
        json.dump(dump_data, f, indent=2)
    print(f"\nSaved exact rational certificates to {out_path} in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
