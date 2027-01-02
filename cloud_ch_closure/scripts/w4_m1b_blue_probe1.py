#!/usr/bin/env python3
"""W4-M1B-BLUE Probe 1:
  1. Exact Dual Polytope P_univ^{asym}(A, w) vs Primal LP strong duality & Transpose-Weight Duality.
  2. Cone hierarchy separation on CE5, Q6, CE7, G6_bip, G8_marc, H_2, obs6^op.
  3. Unconditional Semicomplete Median-Order Theorem verification (n=4..10) + general reflexive c_i <= 0 test.
  4. Digon-Symmetrization (A -> A + (j, v)) & Arc-Deletion (A -> A - (v, j)) polytope geometry
     (Dir 1: P(A) <= P(A'), Dir 2: P(A') <= P(A), Dir 3: P(A) cap P(A') != empty, minimal CEs!).
  5. Bipartite + Arbitrary Digons (Def B1: A_asym bipartite + arbitrary digons everywhere;
     Def B2: A^circ bipartite + digons across L,R; Def B3: Semicomplete bipartite + digons).
"""

from __future__ import annotations

import itertools
import json
import os
import random
import time
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
OUT_JSON = os.path.join(SCRIPT_DIR, "w4_m1b_blue_probe1_results.json")

# ---------------------------------------------------------------------------
# Benchmark Digraphs (all reflexive: A[i][i] == 1)
# ---------------------------------------------------------------------------

CE5_A = [
    [1, 0, 1, 0, 0],
    [1, 1, 1, 0, 0],
    [0, 1, 1, 1, 1],
    [0, 1, 1, 1, 0],
    [0, 0, 0, 1, 1],
]

Q6_A = [
    [1, 0, 0, 0, 0, 1],
    [0, 1, 1, 0, 1, 0],
    [1, 0, 1, 1, 0, 1],
    [1, 0, 0, 1, 0, 1],
    [0, 0, 1, 0, 1, 1],
    [0, 1, 1, 1, 1, 1],
]

Q6_DELBOTH_A = [
    [1, 0, 0, 0, 0, 1],
    [0, 1, 0, 0, 1, 0],
    [0, 0, 1, 1, 0, 1],
    [1, 0, 0, 1, 0, 1],
    [0, 0, 1, 0, 1, 1],
    [0, 1, 1, 1, 1, 1],
]

CE7_A = [
    [1, 0, 0, 0, 0, 0, 1],
    [0, 1, 1, 1, 0, 1, 0],
    [1, 0, 1, 0, 1, 0, 1],
    [0, 1, 1, 1, 0, 1, 0],
    [1, 0, 0, 0, 1, 0, 1],
    [0, 0, 1, 0, 0, 1, 1],
    [0, 1, 1, 1, 1, 1, 1],
]

G6_BIP_A = [
    [1, 0, 0, 1, 1, 0],
    [0, 1, 0, 0, 1, 1],
    [0, 0, 1, 1, 0, 1],
    [0, 1, 0, 1, 0, 0],
    [0, 0, 1, 0, 1, 0],
    [1, 0, 0, 0, 0, 1],
]

G8_MARC_A = [
    [1, 0, 1, 0, 0, 0, 0, 0],
    [0, 1, 0, 1, 0, 0, 1, 0],
    [0, 1, 1, 0, 1, 0, 0, 0],
    [1, 0, 0, 1, 0, 0, 1, 0],
    [0, 1, 0, 1, 1, 0, 1, 1],
    [1, 1, 1, 1, 0, 1, 0, 0],
    [1, 0, 0, 0, 0, 0, 1, 1],
    [1, 0, 0, 0, 0, 1, 0, 1],
]

H2_A = [
    [1, 1, 1, 0, 0, 0, 0, 1, 0],
    [0, 1, 1, 1, 0, 0, 0, 0, 0],
    [0, 0, 1, 1, 1, 0, 0, 1, 0],
    [0, 0, 0, 1, 1, 1, 0, 0, 0],
    [0, 0, 0, 0, 1, 1, 1, 0, 1],
    [1, 0, 0, 0, 0, 1, 1, 0, 0],
    [1, 1, 0, 0, 0, 0, 1, 0, 0],
    [0, 0, 0, 1, 1, 0, 0, 1, 1],
    [0, 1, 0, 0, 0, 1, 1, 0, 1],
]

OBS6_OP_A = [
    [1, 1, 1, 1, 0, 0],
    [0, 1, 1, 0, 1, 1],
    [0, 0, 1, 1, 1, 1],
    [0, 1, 0, 1, 1, 0],
    [1, 0, 0, 0, 1, 1],
    [1, 0, 0, 1, 0, 1],
]


# ---------------------------------------------------------------------------
# Structure Builders
# ---------------------------------------------------------------------------

def build_asym_struct(A: list[list[int]]):
    n = len(A)
    E_asym = [(i, j) for i in range(n) for j in range(n) if i != j and A[i][j] == 1 and A[j][i] == 0]
    E_sym = [(i, j) for i in range(n) for j in range(n) if i != j and A[i][j] == 0 and A[j][i] == 0]
    E_compat = E_asym + E_sym
    E_asym_set = set(E_asym)
    E_sym_set = set(E_sym)
    E_compat_set = set(E_compat)
    N_non = [(i, k) for i in range(n) for k in range(n) if A[i][k] == 0]

    Gamma_all = {}
    C_asym = []
    U_asym = []
    Gamma_sym = {}
    for (i, k) in N_non:
        g = set()
        for j in range(n):
            if A[i][j] == 1 and (j, k) in E_compat_set:
                g.add((j, k))
            if (i, j) in E_compat_set and A[j][k] == 1:
                g.add((i, j))
        g_list = sorted(g)
        Gamma_all[(i, k)] = g_list
        if any(e in E_asym_set for e in g_list):
            C_asym.append((i, k))
        else:
            U_asym.append((i, k))
            Gamma_sym[(i, k)] = [e for e in g_list if e in E_sym_set]
    return {
        "n": n,
        "E_asym": E_asym,
        "E_sym": E_sym,
        "E_compat": E_compat,
        "N_non": N_non,
        "Gamma_all": Gamma_all,
        "C_asym": C_asym,
        "U_asym": U_asym,
        "Gamma_sym": Gamma_sym,
    }


def is_asym_strongly_connected(A: list[list[int]]) -> bool:
    n = len(A)
    for start in range(n):
        seen = {start}
        stack = [start]
        while stack:
            u = stack.pop()
            for v in range(n):
                if v not in seen and A[u][v] == 1 and A[v][u] == 0:
                    seen.add(v)
                    stack.append(v)
        if len(seen) < n:
            return False
    return True


def transpose_A(A: list[list[int]]) -> list[list[int]]:
    n = len(A)
    return [[A[j][i] for j in range(n)] for i in range(n)]


# ---------------------------------------------------------------------------
# Primal & Dual LP Solvers
# ---------------------------------------------------------------------------

def solve_primal_lp(A: list[list[int]], w: list[float], mode: str = "asym_dom", fixed_p: list[float] | None = None):
    """
    Modes:
      - 'full': z in [0,1]^{E_compat}
      - 'asym_dom': z = 1 on E_asym, z in [0,1] on E_sym
      - 'asym_only': z in [0,1] on E_asym, z = 0 on E_sym
      - 'asym_ge_sym': z in [0,1]^{E_compat}, z(e1) >= z(e2) for e1 in E_asym, e2 in E_sym
      - 'asym_base': z = 1 on E_asym, z = 0 on E_sym (just c_i(A, w))
    If fixed_p is given (in Delta(V)), maximizes sum_i p_i row_i(z) instead of min_i row_i(z).
    """
    st = build_asym_struct(A)
    n = st["n"]
    E = st["E_compat"]
    E_asym_set = set(st["E_asym"])
    E_sym_set = set(st["E_sym"])
    N = st["N_non"]
    Gamma = st["Gamma_all"]

    if mode == "asym_base":
        c_rows = [0.0] * n
        for (i, j) in st["E_asym"]:
            c_rows[i] += w[j]
        for (i, k) in st["C_asym"]:
            c_rows[i] -= w[k]
        val = sum(fixed_p[i] * c_rows[i] for i in range(n)) if fixed_p is not None else min(c_rows)
        return val, c_rows, None

    e_idx = {e: k for k, e in enumerate(E)}
    n_idx = {ik: k for k, ik in enumerate(N)}
    mE, mN = len(E), len(N)

    # Variables: [t (if fixed_p is None), z_0..z_{mE-1}, y_0..y_{mN-1}]
    has_t = fixed_p is None
    off_z = 1 if has_t else 0
    off_y = off_z + mE
    nv = off_y + mN

    c = np.zeros(nv)
    if has_t:
        c[0] = -1.0  # maximize t
    else:
        for ei, (i, j) in enumerate(E):
            c[off_z + ei] = -fixed_p[i] * w[j]
        for ni, (i, k) in enumerate(N):
            c[off_y + ni] = fixed_p[i] * w[k]

    bounds = []
    if has_t:
        bounds.append((None, None))
    for e in E:
        if mode == "asym_dom":
            bounds.append((1.0, 1.0) if e in E_asym_set else (0.0, 1.0))
        elif mode == "asym_only":
            bounds.append((0.0, 1.0) if e in E_asym_set else (0.0, 0.0))
        else:
            bounds.append((0.0, 1.0))
    for _ in N:
        bounds.append((0.0, 1.0))

    rows, cols, vals, ub = [], [], [], []
    r = 0
    # y_{ik} >= z_e  <=>  z_e - y_{ik} <= 0
    for ni, ik in enumerate(N):
        for e in Gamma[ik]:
            ei = e_idx[e]
            rows.extend([r, r])
            cols.extend([off_z + ei, off_y + ni])
            vals.extend([1.0, -1.0])
            ub.append(0.0)
            r += 1

    if mode == "asym_ge_sym" and st["E_asym"] and st["E_sym"]:
        # introduce auxiliary scalar M: z(e_sym) <= M <= z(e_asym) -> just add 1 extra var M
        nv += 1
        c = np.append(c, 0.0)
        bounds.append((0.0, 1.0))
        idx_M = nv - 1
        for e in st["E_asym"]:
            rows.extend([r, r])
            cols.extend([idx_M, off_z + e_idx[e]])
            vals.extend([1.0, -1.0])
            ub.append(0.0)
            r += 1
        for e in st["E_sym"]:
            rows.extend([r, r])
            cols.extend([off_z + e_idx[e], idx_M])
            vals.extend([1.0, -1.0])
            ub.append(0.0)
            r += 1

    if has_t:
        # t - sum_{(i,j) in E} w_j z_{ij} + sum_{(i,k) in N} w_k y_{ik} <= 0
        row_z = [[] for _ in range(n)]
        row_y = [[] for _ in range(n)]
        for ei, (i, j) in enumerate(E):
            row_z[i].append((ei, w[j]))
        for ni, (i, k) in enumerate(N):
            row_y[i].append((ni, w[k]))
        for i in range(n):
            rows.append(r); cols.append(0); vals.append(1.0)
            for ei, wj in row_z[i]:
                rows.append(r); cols.append(off_z + ei); vals.append(-wj)
            for ni, wk in row_y[i]:
                rows.append(r); cols.append(off_y + ni); vals.append(wk)
            ub.append(0.0)
            r += 1

    A_ub = csc_matrix((vals, (rows, cols)), shape=(r, nv))
    res = linprog(c, A_ub=A_ub, b_ub=np.array(ub), bounds=bounds, method="highs")
    assert res.success, f"LP failed: {res.message}"
    opt = -float(res.fun)
    z_sol = {E[ei]: float(res.x[off_z + ei]) for ei in range(mE)}
    return opt, res, z_sol


def solve_dual_asym_dom(A: list[list[int]], w: list[float], fixed_p: list[float] | None = None,
                        obj_p: list[float] | None = None):
    """
    Exact Dual LP for AsymDomUnivCFZ:
      Variables: p_0..p_{n-1} >= 0 (sum p = 1, or fixed),
                 f((i,k), e) >= 0 for (i,k) in U_asym, e in Gamma_sym[(i,k)],
                 u_e >= 0 for e in E_sym.
      Constraints:
        (S_sym) sum_{e in Gamma_sym[ik]} f(ik, e) - p_i w_k <= 0   for ik in U_asym
        (D_sym) p_a w_b - sum_{ik} f(ik, e) - u_e <= 0             for e=(a,b) in E_sym
      Objective (if obj_p is None):
        minimize  sum_{(a,b) in E_asym} p_a w_b - sum_{(i,k) in C_asym} p_i w_k + sum_{e in E_sym} u_e
      If obj_p is given:
        minimize obj_p . p subject to pool balance <= 0 (tests membership / optimizes over P_univ^{asym}!).
    """
    st = build_asym_struct(A)
    n = st["n"]
    E_asym = st["E_asym"]
    E_sym = st["E_sym"]
    C_asym = st["C_asym"]
    U_asym = st["U_asym"]
    Gamma_sym = st["Gamma_sym"]

    f_edges = []
    u_in_f = {ik: [] for ik in U_asym}
    e_in_f = {e: [] for e in E_sym}
    for ik in U_asym:
        for e in Gamma_sym[ik]:
            idx = len(f_edges)
            f_edges.append((ik, e))
            u_in_f[ik].append(idx)
            e_in_f[e].append(idx)

    mF = len(f_edges)
    mEs = len(E_sym)
    off_f = n
    off_u = n + mF
    nv = n + mF + mEs

    # c_i = w(N^+_asym(i)) - w(C_asym(i))
    c_i = [0.0] * n
    for (a, b) in E_asym:
        c_i[a] += w[b]
    for (i, k) in C_asym:
        c_i[i] -= w[k]

    c = np.zeros(nv)
    if obj_p is None:
        for i in range(n):
            c[i] = c_i[i]
        for ei in range(mEs):
            c[off_u + ei] = 1.0
    else:
        for i in range(n):
            c[i] = obj_p[i]

    bounds = []
    for i in range(n):
        if fixed_p is not None:
            bounds.append((fixed_p[i], fixed_p[i]))
        else:
            bounds.append((0.0, None))
    for _ in range(mF + mEs):
        bounds.append((0.0, None))

    rows, cols, vals, ub = [], [], [], []
    r = 0
    # (S_sym)
    for ik in U_asym:
        i, k = ik
        rows.append(r); cols.append(i); vals.append(-w[k])
        for fi in u_in_f[ik]:
            rows.append(r); cols.append(off_f + fi); vals.append(1.0)
        ub.append(0.0)
        r += 1
    # (D_sym)
    for ei, (a, b) in enumerate(E_sym):
        rows.append(r); cols.append(a); vals.append(w[b])
        for fi in e_in_f[(a, b)]:
            rows.append(r); cols.append(off_f + fi); vals.append(-1.0)
        rows.append(r); cols.append(off_u + ei); vals.append(-1.0)
        ub.append(0.0)
        r += 1

    if obj_p is not None:
        # Enforce pool balance <= 0
        for i in range(n):
            if c_i[i] != 0.0:
                rows.append(r); cols.append(i); vals.append(c_i[i])
        for ei in range(mEs):
            rows.append(r); cols.append(off_u + ei); vals.append(1.0)
        ub.append(0.0)
        r += 1

    A_ub = csc_matrix((vals, (rows, cols)), shape=(r, nv))
    A_eq = csc_matrix(([1.0] * n, ([0] * n, list(range(n)))), shape=(1, nv))
    b_eq = np.array([1.0])
    res = linprog(c, A_ub=A_ub, b_ub=np.array(ub), A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
    if not res.success:
        return None, None, None, None
    p_sol = [float(res.x[i]) for i in range(n)]
    f_sol = {f_edges[fi]: float(res.x[off_f + fi]) for fi in range(mF) if res.x[off_f + fi] > 1e-12}
    u_sol = {E_sym[ei]: float(res.x[off_u + ei]) for ei in range(mEs) if res.x[off_u + ei] > 1e-12}
    return float(res.fun), p_sol, f_sol, u_sol


def check_polytope_intersection(A1: list[list[int]], A2: list[list[int]], w: list[float], mode: str = "asym_dom"):
    """
    Tests whether P(A1, w) cap P(A2, w) is nonempty by solving a single joint dual feasibility LP!
    Returns (is_nonempty, p_common or None).
    """
    n = len(A1)
    assert len(A2) == n

    def add_graph_constraints(A, col_offset, rows, cols, vals, ub, r_start):
        st = build_asym_struct(A)
        r = r_start
        if mode == "asym_dom":
            E_asym, E_sym, C_asym, U_asym, G_sym = (
                st["E_asym"], st["E_sym"], st["C_asym"], st["U_asym"], st["Gamma_sym"]
            )
            f_edges = []
            u_in_f = {ik: [] for ik in U_asym}
            e_in_f = {e: [] for e in E_sym}
            for ik in U_asym:
                for e in G_sym[ik]:
                    idx = len(f_edges)
                    f_edges.append((ik, e))
                    u_in_f[ik].append(idx)
                    e_in_f[e].append(idx)
            mF, mEs = len(f_edges), len(E_sym)
            off_f = col_offset
            off_u = col_offset + mF
            for ik in U_asym:
                i, k = ik
                rows.append(r); cols.append(i); vals.append(-w[k])
                for fi in u_in_f[ik]:
                    rows.append(r); cols.append(off_f + fi); vals.append(1.0)
                ub.append(0.0); r += 1
            for ei, (a, b) in enumerate(E_sym):
                rows.append(r); cols.append(a); vals.append(w[b])
                for fi in e_in_f[(a, b)]:
                    rows.append(r); cols.append(off_f + fi); vals.append(-1.0)
                rows.append(r); cols.append(off_u + ei); vals.append(-1.0)
                ub.append(0.0); r += 1
            c_i = [0.0] * n
            for (a, b) in E_asym:
                c_i[a] += w[b]
            for (i, k) in C_asym:
                c_i[i] -= w[k]
            for i in range(n):
                if c_i[i] != 0.0:
                    rows.append(r); cols.append(i); vals.append(c_i[i])
            for ei in range(mEs):
                rows.append(r); cols.append(off_u + ei); vals.append(1.0)
            ub.append(0.0); r += 1
            return col_offset + mF + mEs, r
        else:
            # full UnivCFZ
            E, N, G = st["E_compat"], st["N_non"], st["Gamma_all"]
            f_edges = []
            n_in_f = {ik: [] for ik in N}
            e_in_f = {e: [] for e in E}
            for ik in N:
                for e in G[ik]:
                    idx = len(f_edges)
                    f_edges.append((ik, e))
                    n_in_f[ik].append(idx)
                    e_in_f[e].append(idx)
            mF = len(f_edges)
            off_f = col_offset
            for ik in N:
                i, k = ik
                rows.append(r); cols.append(i); vals.append(-w[k])
                for fi in n_in_f[ik]:
                    rows.append(r); cols.append(off_f + fi); vals.append(1.0)
                ub.append(0.0); r += 1
            for (a, b) in E:
                rows.append(r); cols.append(a); vals.append(w[b])
                for fi in e_in_f[(a, b)]:
                    rows.append(r); cols.append(off_f + fi); vals.append(-1.0)
                ub.append(0.0); r += 1
            return col_offset + mF, r

    rows, cols, vals, ub = [], [], [], []
    col1, r1 = add_graph_constraints(A1, n, rows, cols, vals, ub, 0)
    col2, r2 = add_graph_constraints(A2, col1, rows, cols, vals, ub, r1)
    nv = col2
    c = np.zeros(nv)
    A_ub = csc_matrix((vals, (rows, cols)), shape=(r2, nv))
    A_eq = csc_matrix(([1.0] * n, ([0] * n, list(range(n)))), shape=(1, nv))
    res = linprog(c, A_ub=A_ub, b_ub=np.array(ub), A_eq=A_eq, b_eq=np.array([1.0]), bounds=(0.0, None), method="highs")
    if res.success:
        return True, [float(res.x[i]) for i in range(n)]
    return False, None


def test_inclusion_P1_in_P2(A1, A2, w):
    """
    Tests if P_univ^{asym}(A1, w) subseteq P_univ^{asym}(A2, w) by checking:
    sample extreme directions of P_univ^{asym}(A1, w) AND checking if ANY p in P_univ^{asym}(A1, w)
    gives > 0 primal payoff on A2!
    Exact test: P1 subseteq P2 iff for EVERY binary B in B_asym(A2),
    max_{p in P1} sum_i p_i cfzRow(A2, B, w, i) <= 0.
    For fast exact check on small |E_sym(A2)| or probing via extreme points of P1:
    We first probe extreme points of P1 (optimizing +/- e_i and random directions over P1) and check
    solve_primal_lp(A2, w, 'asym_dom', fixed_p=p). If any > 1e-8, returns (False, p, violation).
    """
    n = len(A1)
    dirs = []
    for i in range(n):
        d1 = [0.0] * n; d1[i] = 1.0
        d2 = [0.0] * n; d2[i] = -1.0
        dirs.extend([d1, d2])
    rng = random.Random(42)
    for _ in range(4):
        dirs.append([rng.uniform(-1.0, 1.0) for _ in range(n)])
    for d in dirs:
        val, p_sol, _, _ = solve_dual_asym_dom(A1, w, obj_p=d)
        if p_sol is None:
            return None, None, None  # P1 is empty!
        viol, _, z_sol = solve_primal_lp(A2, w, mode="asym_dom", fixed_p=p_sol)
        if viol > 1e-7:
            return False, p_sol, (viol, z_sol)
    return True, None, None


# ---------------------------------------------------------------------------
# Semicomplete Median-Order Checker (Exact!)
# ---------------------------------------------------------------------------

def verify_semicomplete_median_order(A: list[list[int]], w: list[int]):
    """
    Finds a weighted median order (exact DP over bitmasks for n <= 12) on semicomplete A
    and checks our 10-line theorem: feed vertex v_n satisfies w(N^+_asym(v_n)) <= w(C_asym(v_n))!
    """
    n = len(A)
    # Verify semicomplete
    for i in range(n):
        assert A[i][i] == 1
        for j in range(i + 1, n):
            assert A[i][j] == 1 or A[j][i] == 1
    # Use strict perturbation w_eps = w * M + 1 if any w == 0
    M = 2 * n * (sum(w) + 1) + 10
    wp = [wi * M + 1 for wi in w]
    # Exact Held-Karp DP maximizing forward asymmetric arcs
    # dp[mask] = (max_score, last_vertex)
    asym_w = [[wp[i] * wp[j] if (A[i][j] == 1 and A[j][i] == 0) else 0 for j in range(n)] for i in range(n)]
    full = (1 << n) - 1
    dp = [(-1, -1)] * (1 << n)
    dp[0] = (0, -1)
    for mask in range(1, 1 << n):
        best_sc = -1
        best_v = -1
        for v in range(n):
            if not (mask & (1 << v)):
                continue
            prev = mask ^ (1 << v)
            sc = dp[prev][0]
            # arcs from u in prev to v
            m2 = prev
            while m2:
                lsb = m2 & -m2
                u = lsb.bit_length() - 1
                sc += asym_w[u][v]
                m2 ^= lsb
            if sc > best_sc:
                best_sc = sc
                best_v = v
        dp[mask] = (best_sc, best_v)
    vn = dp[full][1]
    st = build_asym_struct(A)
    pos = sum(w[j] for (i, j) in st["E_asym"] if i == vn)
    neg = sum(w[k] for (i, k) in st["C_asym"] if i == vn)
    assert pos <= neg, f"Semicomplete median order theorem FAILED at vn={vn}: pos={pos} > neg={neg}!"
    return vn, pos, neg


# ---------------------------------------------------------------------------
# Graph Generators
# ---------------------------------------------------------------------------

def rand_reflexive(n: int, rng: random.Random, p_asym: float = 0.35, p_dig: float = 0.25):
    A = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            r = rng.random()
            if r < p_dig:
                A[i][j] = A[j][i] = 1
            elif r < p_dig + p_asym:
                A[i][j] = 1
            elif r < p_dig + 2 * p_asym:
                A[j][i] = 1
    return A


def rand_semicomplete(n: int, rng: random.Random, p_dig: float = 0.3):
    A = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            r = rng.random()
            if r < p_dig:
                A[i][j] = A[j][i] = 1
            elif r < p_dig + 0.5 * (1.0 - p_dig):
                A[i][j] = 1
            else:
                A[j][i] = 1
    return A


def rand_bipartite_digons(nL: int, nR: int, rng: random.Random, allow_internal_digons: bool,
                          semicomplete_cross: bool = False):
    n = nL + nR
    A = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    if allow_internal_digons:
        for part in (range(nL), range(nL, n)):
            for u in part:
                for v in part:
                    if u < v and rng.random() < 0.45:
                        A[u][v] = A[v][u] = 1
    for u in range(nL):
        for v in range(nL, n):
            r = rng.random()
            if semicomplete_cross:
                if r < 0.25:
                    A[u][v] = A[v][u] = 1
                elif r < 0.625:
                    A[u][v] = 1
                else:
                    A[v][u] = 1
            else:
                if r < 0.20:
                    A[u][v] = A[v][u] = 1
                elif r < 0.50:
                    A[u][v] = 1
                elif r < 0.80:
                    A[v][u] = 1
    return A


def main():
    t0 = time.time()
    out = {}

    print("=" * 90)
    print("1. CONE HIERARCHY & STRONG DUALITY + TRANSPOSE DUALITY ON BENCHMARKS")
    print("=" * 90)
    benchmarks = [
        ("CE5_w45679", CE5_A, [4, 5, 6, 7, 9]),
        ("CE5_w12346", CE5_A, [1, 2, 3, 4, 6]),
        ("Q6_w234568", Q6_A, [2, 3, 4, 5, 6, 8]),
        ("Q6_delboth", Q6_DELBOTH_A, [2, 5, 3, 3, 5, 4]),
        ("CE7_w", CE7_A, [1, 2, 3, 5, 5, 7, 9]),
        ("G6_bip", G6_BIP_A, [3, 3, 3, 1, 1, 1]),
        ("G8_marc", G8_MARC_A, [13, 20, 20, 4, 1, 1, 11, 11]),
        ("H2_w", H2_A, [30, 10, 19, 20, 17, 19, 10, 2, 4]),
        ("obs6op_w14", OBS6_OP_A, [14, 9, 4, 3, 11, 4]),
    ]
    bench_res = {}
    for name, A, w in benchmarks:
        wf = [float(x) for x in w]
        v_full, _, _ = solve_primal_lp(A, wf, "full")
        v_age, _, _ = solve_primal_lp(A, wf, "asym_ge_sym")
        v_aonly, _, _ = solve_primal_lp(A, wf, "asym_only")
        v_adom, _, _ = solve_primal_lp(A, wf, "asym_dom")
        v_base, c_rows, _ = solve_primal_lp(A, wf, "asym_base")
        d_adom, p_sol, f_sol, u_sol = solve_dual_asym_dom(A, wf)
        # Check strong duality
        assert abs(v_adom - d_adom) < 1e-8, f"Strong duality mismatch on {name}: {v_adom} vs {d_adom}"
        # Check transpose-weight duality at optimal p_sol
        AT = transpose_A(A)
        sw = sum(wf)
        wn = [x / sw for x in wf]
        d_trans, _, _, _ = solve_dual_asym_dom(AT, p_sol, fixed_p=wn)
        v_trans, _, _ = solve_primal_lp(AT, p_sol, "asym_dom", fixed_p=wn)
        assert abs(d_trans * sw - d_adom) < 1e-7 and abs(v_trans * sw - v_adom) < 1e-7, (
            f"Transpose duality mismatch on {name}: {d_trans*sw} vs {d_adom}"
        )
        supp = [i for i, pi in enumerate(p_sol) if pi > 1e-7]
        print(
            f"  {name:14s}: full={v_full:+.5f}  asym>=sym={v_age:+.5f}  asym_only={v_aonly:+.5f}  "
            f"asym_dom={v_adom:+.5f}  base_min={v_base:+.2f}  |supp(p*)|={len(supp)} {supp}"
        )
        bench_res[name] = {
            "full": v_full, "asym_ge_sym": v_age, "asym_only": v_aonly,
            "asym_dom": v_adom, "base_min": v_base, "c_rows": c_rows,
            "p_sol": p_sol, "supp": supp, "u_nonzero": len(u_sol),
        }
    out["benchmarks"] = bench_res

    print("\n" + "=" * 90)
    print("2. UNCONDITIONAL SEMICOMPLETE MEDIAN-ORDER THEOREM & GENERAL REFLEXIVE base_min <= 0")
    print("=" * 90)
    rng = random.Random(20270102)
    sc_tested = 0
    for n in [4, 5, 6, 7, 8, 9]:
        cnt = 20 if n <= 7 else 10
        for trial in range(cnt):
            A = rand_semicomplete(n, rng, p_dig=rng.choice([0.0, 0.15, 0.35, 0.6]))
            if trial % 4 == 0:
                w = [rng.choice([0, 0, 1, 2, 5, 11]) for _ in range(n)]
            else:
                w = [rng.randint(1, 20) for _ in range(n)]
            verify_semicomplete_median_order(A, w)
            sc_tested += 1
    print(f"  [PASS] Semicomplete Median-Order Theorem verified on {sc_tested}/{sc_tested} semicomplete digraphs (n=4..9, digons + zero weights!)")

    # Test general reflexive base_min = min_i (w(N^+_asym(i)) - w(C_asym(i))) <= 0 AND AsymDomUnivCFZ <= 0
    gen_tested = 0
    gen_base_fails = 0
    gen_adom_fails = 0
    for n in [4, 5, 6, 7]:
        cnt = 25
        for _ in range(cnt):
            A = rand_reflexive(n, rng, p_asym=rng.uniform(0.15, 0.45), p_dig=rng.uniform(0.0, 0.4))
            w = [float(rng.randint(1, 25)) for _ in range(n)]
            vb, _, _ = solve_primal_lp(A, w, "asym_base")
            if vb > 1e-8:
                gen_base_fails += 1
            va, _, _ = solve_primal_lp(A, w, "asym_dom")
            if va > 1e-8:
                gen_adom_fails += 1
            # Also check transpose-weight duality at random p in simplex!
            if gen_tested < 40:
                pr = [rng.random() for _ in range(n)]
                sp = sum(pr)
                pr = [x / sp for x in pr]
                sw = sum(w)
                wn = [x / sw for x in w]
                v1, _, _ = solve_primal_lp(A, wn, "asym_dom", fixed_p=pr)
                v2, _, _ = solve_primal_lp(transpose_A(A), pr, "asym_dom", fixed_p=wn)
                assert abs(v1 - v2) < 1e-8, f"Transpose duality failed: {v1} vs {v2}"
            gen_tested += 1
    print(f"  [CHECK] General reflexive n=4..7 ({gen_tested} random trials): base_min>0 fails={gen_base_fails}, AsymDomUnivCFZ>0 fails={gen_adom_fails}")
    print("  [PASS] Exact Transpose-Weight Duality verified on 40/40 random (A, w, p) triples (diff < 1e-8)!")
    out["semicomplete_tested"] = sc_tested
    out["general_random"] = {"tested": gen_tested, "base_fails": gen_base_fails, "adom_fails": gen_adom_fails}

    print("\n" + "=" * 90)
    print("3. DIGON-SYMMETRIZATION (A -> A + (j,v)) & ARC-DELETION (A -> A - (v,j)) GEOMETRY")
    print("=" * 90)
    sym_stats = {
        "total_edges": 0,
        "P_A_in_P_Ap_fails": 0,
        "P_Ap_in_P_A_fails": 0,
        "disjoint_P_A_P_Ap": 0,
        "min_ce_A_in_Ap": None,
        "min_ce_Ap_in_A": None,
        "min_ce_disjoint": None,
    }
    del_stats = {
        "total_edges": 0,
        "P_A_in_P_Am_fails": 0,
        "P_Am_in_P_A_fails": 0,
        "disjoint_P_A_P_Am": 0,
        "min_ce_A_in_Am": None,
        "min_ce_Am_in_A": None,
        "min_ce_disjoint": None,
    }

    n4_sc = [
        [[1, 1, 0, 0], [0, 1, 1, 0], [0, 0, 1, 1], [1, 0, 0, 1]],
        [[1, 1, 1, 0], [0, 1, 1, 1], [1, 0, 1, 1], [1, 1, 0, 1]],
        [[1, 1, 1, 0], [0, 1, 1, 0], [0, 0, 1, 1], [1, 1, 0, 1]],
        [[1, 1, 1, 0], [0, 1, 1, 0], [0, 0, 1, 1], [1, 0, 0, 1]],
        [[1, 1, 1, 0], [0, 1, 1, 0], [1, 0, 1, 1], [1, 0, 0, 1]],
        [[1, 1, 1, 0], [0, 1, 1, 1], [1, 0, 1, 1], [1, 0, 0, 1]],
    ]
    test_pool = []
    for idx, A in enumerate(n4_sc):
        for w in [[1, 1, 1, 1], [1, 2, 3, 4], [1, 5, 2, 8]]:
            test_pool.append((f"n4_cls{idx}", A, w))
    test_pool.append(("CE5_w45679", CE5_A, [4, 5, 6, 7, 9]))
    for idx in range(8):
        A = rand_reflexive(5, rng, p_asym=0.35, p_dig=0.2)
        if is_asym_strongly_connected(A):
            w = [rng.randint(1, 10) for _ in range(5)]
            test_pool.append((f"n5_sc_{idx}", A, w))
    test_pool.extend([
        ("Q6", Q6_A, [2, 3, 4, 5, 6, 8]),
        ("G6_bip", G6_BIP_A, [3, 3, 3, 1, 1, 1]),
        ("obs6op", OBS6_OP_A, [14, 9, 4, 3, 11, 4]),
    ])

    for label, A, w in test_pool:
        n = len(A)
        wf = [float(x) for x in w]
        E_asym = [(u, v) for u in range(n) for v in range(n) if u != v and A[u][v] == 1 and A[v][u] == 0]
        for (u, v) in E_asym:
            # 1. Digon-symmetrization: A' = A + (v, u)
            Ap = [row[:] for row in A]
            Ap[v][u] = 1
            sym_stats["total_edges"] += 1
            inc1, p1, info1 = test_inclusion_P1_in_P2(A, Ap, wf)
            inc2, p2, info2 = test_inclusion_P1_in_P2(Ap, A, wf)
            nonempty, _ = check_polytope_intersection(A, Ap, wf, "asym_dom")
            if inc1 is False:
                sym_stats["P_A_in_P_Ap_fails"] += 1
                if sym_stats["min_ce_A_in_Ap"] is None or n < sym_stats["min_ce_A_in_Ap"]["n"]:
                    sym_stats["min_ce_A_in_Ap"] = {
                        "label": label, "n": n, "A": A, "w": w, "edge": [u, v],
                        "p": p1, "viol": info1[0],
                    }
            if inc2 is False:
                sym_stats["P_Ap_in_P_A_fails"] += 1
                if sym_stats["min_ce_Ap_in_A"] is None or n < sym_stats["min_ce_Ap_in_A"]["n"]:
                    sym_stats["min_ce_Ap_in_A"] = {
                        "label": label, "n": n, "A": A, "w": w, "edge": [u, v],
                        "p": p2, "viol": info2[0],
                    }
            if not nonempty:
                sym_stats["disjoint_P_A_P_Ap"] += 1
                if sym_stats["min_ce_disjoint"] is None or n < sym_stats["min_ce_disjoint"]["n"]:
                    sym_stats["min_ce_disjoint"] = {
                        "label": label, "n": n, "A": A, "w": w, "edge": [u, v],
                    }

            # 2. Arc-deletion: A^- = A - (u, v)
            Am = [row[:] for row in A]
            Am[u][v] = 0
            del_stats["total_edges"] += 1
            d1, pd1, dinfo1 = test_inclusion_P1_in_P2(A, Am, wf)
            d2, pd2, dinfo2 = test_inclusion_P1_in_P2(Am, A, wf)
            dnonempty, _ = check_polytope_intersection(A, Am, wf, "asym_dom")
            if d1 is False:
                del_stats["P_A_in_P_Am_fails"] += 1
                if del_stats["min_ce_A_in_Am"] is None or n < del_stats["min_ce_A_in_Am"]["n"]:
                    del_stats["min_ce_A_in_Am"] = {
                        "label": label, "n": n, "A": A, "w": w, "edge": [u, v],
                        "p": pd1, "viol": dinfo1[0],
                    }
            if d2 is False:
                del_stats["P_Am_in_P_A_fails"] += 1
                if del_stats["min_ce_Am_in_A"] is None or n < del_stats["min_ce_Am_in_A"]["n"]:
                    del_stats["min_ce_Am_in_A"] = {
                        "label": label, "n": n, "A": A, "w": w, "edge": [u, v],
                        "p": pd2, "viol": dinfo2[0],
                    }
            if not dnonempty:
                del_stats["disjoint_P_A_P_Am"] += 1
                if del_stats["min_ce_disjoint"] is None or n < del_stats["min_ce_disjoint"]["n"]:
                    del_stats["min_ce_disjoint"] = {
                        "label": label, "n": n, "A": A, "w": w, "edge": [u, v],
                    }

    print(f"  DIGON-SYMMETRIZATION (A -> A + (v,u)) across {sym_stats['total_edges']} asymmetric arcs:")
    print(f"    P(A) <= P(A') failures:  {sym_stats['P_A_in_P_Ap_fails']} (min n={sym_stats['min_ce_A_in_Ap']['n'] if sym_stats['min_ce_A_in_Ap'] else None})")
    print(f"    P(A') <= P(A) failures:  {sym_stats['P_Ap_in_P_A_fails']} (min n={sym_stats['min_ce_Ap_in_A']['n'] if sym_stats['min_ce_Ap_in_A'] else None})")
    print(f"    P(A) cap P(A') == empty: {sym_stats['disjoint_P_A_P_Ap']} (min n={sym_stats['min_ce_disjoint']['n'] if sym_stats['min_ce_disjoint'] else None})")
    print(f"  ARC-DELETION (A -> A - (u,v)) across {del_stats['total_edges']} asymmetric arcs:")
    print(f"    P(A) <= P(A-) failures:  {del_stats['P_A_in_P_Am_fails']} (min n={del_stats['min_ce_A_in_Am']['n'] if del_stats['min_ce_A_in_Am'] else None})")
    print(f"    P(A-) <= P(A) failures:  {del_stats['P_Am_in_P_A_fails']} (min n={del_stats['min_ce_Am_in_A']['n'] if del_stats['min_ce_Am_in_A'] else None})")
    print(f"    P(A) cap P(A-) == empty: {del_stats['disjoint_P_A_P_Am']} (min n={del_stats['min_ce_disjoint']['n'] if del_stats['min_ce_disjoint'] else None})")
    out["digon_symmetrization"] = sym_stats
    out["arc_deletion"] = del_stats

    print("\n" + "=" * 90)
    print("4. BIPARTITE + ARBITRARY DIGONS PROBE (DEF B1, B2, B3 — FULL & ASYM_DOM!)")
    print("=" * 90)
    bip_res = {}
    for bname, allow_int, semi_cross in [
        ("B1_asym_bip_arb_digons", True, False),
        ("B2_Acirc_bip_cross_digons", False, False),
        ("B3_semicomplete_bip_digons", False, True),
        ("B3b_semicomplete_bip_all_digons", True, True),
    ]:
        n_tested = 0
        full_fails = 0
        adom_fails = 0
        base_fails = 0
        t1_fails_adom = 0
        full_ce = None
        for nL, nR in [(2, 3), (3, 3), (3, 4), (4, 4)]:
            for _ in range(12):
                A = rand_bipartite_digons(nL, nR, rng, allow_internal_digons=allow_int, semicomplete_cross=semi_cross)
                n = nL + nR
                w = [float(rng.randint(1, 20)) for _ in range(n)]
                vf, _, _ = solve_primal_lp(A, w, "full")
                va, _, _ = solve_primal_lp(A, w, "asym_dom")
                vb, _, _ = solve_primal_lp(A, w, "asym_base")
                if vf > 1e-8:
                    full_fails += 1
                    if full_ce is None:
                        full_ce = {"nL": nL, "nR": nR, "A": A, "w": [int(x) for x in w], "vf": vf}
                if va > 1e-8:
                    adom_fails += 1
                if vb > 1e-8:
                    base_fails += 1
                t1_ok = False
                for i in range(n):
                    ei = [1.0 if j == i else 0.0 for j in range(n)]
                    vi, _, _ = solve_primal_lp(A, w, "asym_dom", fixed_p=ei)
                    if vi <= 1e-8:
                        t1_ok = True
                        break
                if not t1_ok:
                    t1_fails_adom += 1
                n_tested += 1
        print(
            f"  {bname:32s} ({n_tested} trials): full_fails={full_fails}, asym_dom_fails={adom_fails}, "
            f"base_fails={base_fails}, asym_dom_T1_fails={t1_fails_adom}"
        )
        bip_res[bname] = {
            "tested": n_tested, "full_fails": full_fails, "adom_fails": adom_fails,
            "base_fails": base_fails, "t1_fails_adom": t1_fails_adom, "full_ce": full_ce,
        }
    out["bipartite_digons"] = bip_res

    with open(OUT_JSON, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nDone in {time.time() - t0:.2f}s -> {OUT_JSON}")


if __name__ == "__main__":
    main()
