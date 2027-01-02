#!/usr/bin/env python3
"""W3-M1-RED — Task 2: Exact Boundary & Nontrivial Tight Equality-Case Census (n = 4..8).

For any finite reflexive relation A and positive weight vector w > 0, solves the NONDEGENERATE LP:
    V_nondeg(A, w) := max_{z >= 0, sum_{e in E_compat} z_e = 1} min_{i in V} UnivCFZ_i(A, z; w)
AND the A_asym-fixed sub-regime LP:
    V_ageb(A, w)   := max_{z_e = 1 on E_1(A), z_e in [0,1] on E_0(A)} min_{i in V} UnivCFZ_i(A, z; w).

Whenever V_nondeg(A, w) == 0 (or V_ageb(A, w) == 0):
  1. Computes the MAX-SUPPORT primal optimizer z* on the optimal face {z >= 0, sum z = 1, min_i UnivCFZ_i >= 0}
     (via LP maximizing tau subject to z_e >= tau for all e, or maximizing support size via iterative perturbation)
     to distinguish GENUINE FULL-SUPPORT equality cases from sparse/free-arc boundary cases!
  2. Extracts the EXACT rational saddle pair (p*, z*) and EXACT rational dual flow f*
     (verifying in 100% exact fractions.Fraction arithmetic:
        (a) min_i UnivCFZ_i(A, z*; w) == 0,
        (b) p* in Delta(V), sum_e f_{(u,k)->e} <= p*_u w_k, and inflow(e) >= p*_i w_j for ALL e=(i,j) in E_compat!).
  3. Finds the MINIMUM dual support size |supp(p*)|_min (via exact subset search over all subsets S of V for n <= 8!)
     and classifies the induced subdigraph A[supp(p*)]:
       - Strongly connected?
       - Eulerian (admits a strictly positive circulation on A[supp(p*)])?
       - Contains digons / C_3 / C_4?
       - Number of distinct nonzero levels of z* and whether z* uses E_0(A) (non-edges)!
"""

from __future__ import annotations

import itertools
import json
import math
import os
import random
import time
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
OUT_JSON = os.path.join(SCRIPT_DIR, "w3_m1_red_boundary_results.json")


# ---------------------------------------------------------------------------
# Core Exact + LP Utilities
# ---------------------------------------------------------------------------


def build_struct(A: list[list[int]]):
    n = len(A)
    E = []
    e_idx = {}
    e1 = []
    e0 = []
    for i in range(n):
        for j in range(n):
            if i != j and A[j][i] == 0:
                idx = len(E)
                e_idx[(i, j)] = idx
                E.append((i, j))
                if A[i][j] == 1:
                    e1.append(idx)
                else:
                    e0.append(idx)
    Gamma = {}
    K_pairs = []
    for i in range(n):
        for k in range(n):
            if A[i][k] == 1:
                continue
            g = set()
            for j in range(n):
                if A[i][j] == 1 and (j, k) in e_idx:
                    g.add(e_idx[(j, k)])
                if (i, j) in e_idx and A[j][k] == 1:
                    g.add(e_idx[(i, j)])
            gs = sorted(g)
            Gamma[(i, k)] = gs
            if gs:
                K_pairs.append((i, k))
    return n, E, e_idx, e1, e0, Gamma, K_pairs


def solve_primal_dual(A: list[list[int]], w: list[float], mode: str = "simplex", active_rows: list[int] | None = None):
    """Solve primal LP and return (val, z, p, flows_dict).
    If active_rows is provided (subset S of V), restrict min_{i in S} (i.e. dual p supported on S!).
    """
    n, E, e_idx, e1, e0, Gamma, K_pairs = build_struct(A)
    m = len(E)
    nk = len(K_pairs)
    if m == 0:
        return -1e9, None, None, None
    S = list(range(n)) if active_rows is None else list(active_rows)
    ns = len(S)
    s_pos = {v: idx for idx, v in enumerate(S)}

    nv = 1 + m + nk
    c = np.zeros(nv)
    c[0] = -1.0

    rows = []
    cols = []
    vals = []
    # First ns rows: t - sum_{(i,j)} w_j z_{ij} + sum_{(i,k)} w_k y_{ik} <= 0 for i in S
    for r_idx, i in enumerate(S):
        rows.append(r_idx)
        cols.append(0)
        vals.append(1.0)
    for idx, (i, j) in enumerate(E):
        if i in s_pos:
            rows.append(s_pos[i])
            cols.append(1 + idx)
            vals.append(-float(w[j]))
    for pidx, (i, k) in enumerate(K_pairs):
        if i in s_pos:
            rows.append(s_pos[i])
            cols.append(1 + m + pidx)
            vals.append(float(w[k]))

    epi_meta = []
    r = ns
    for pidx, pair in enumerate(K_pairs):
        if pair[0] not in s_pos:
            continue
        yi = 1 + m + pidx
        for e in Gamma[pair]:
            rows.append(r)
            cols.append(1 + e)
            vals.append(1.0)
            rows.append(r)
            cols.append(yi)
            vals.append(-1.0)
            epi_meta.append((pair, E[e]))
            r += 1

    A_ub = csc_matrix((vals, (rows, cols)), shape=(r, nv))
    b_ub = np.zeros(r)

    if mode == "simplex":
        A_eq = csc_matrix((np.ones(m), (np.zeros(m, dtype=int), np.arange(1, 1 + m))), shape=(1, nv))
        b_eq = np.array([1.0])
        bounds = [(None, None)] + [(0.0, 1.0)] * (m + nk)
    elif mode == "ageb":
        if not e1:
            return -1e9, None, None, None
        A_eq = None
        b_eq = None
        e1_set = set(e1)
        bounds = [(None, None)]
        for idx in range(m):
            bounds.append((1.0, 1.0) if idx in e1_set else (0.0, 1.0))
        bounds.extend([(0.0, 1.0)] * nk)
    else:
        raise ValueError(mode)

    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
    if not res.success:
        return -1e9, None, None, None
    val = float(res.x[0])
    z = res.x[1 : 1 + m]
    marg = -res.ineqlin.marginals if res.ineqlin is not None else np.zeros(r)
    p = np.zeros(n)
    for r_idx, i in enumerate(S):
        p[i] = max(0.0, float(marg[r_idx]))
    flows = {}
    for k_i, (pair, edge) in enumerate(epi_meta):
        fv = float(marg[ns + k_i])
        if fv > 1e-11:
            flows[(pair, edge)] = fv
    return val, z, p, flows


def solve_max_support_z_at_zero(A: list[list[int]], w: list[float]):
    """On a tight instance (V_nondeg == 0), find a nontrivial z in [0,1]^E with min_i UnivCFZ_i >= 0
    that MAXIMIZES sum_e z_e (puts as many edges at 1 as possible!), AND also check whether
    a STRICTLY POSITIVE z > 0 (min_e z_e > 0) exists on the optimal face!
    """
    n, E, e_idx, e1, e0, Gamma, K_pairs = build_struct(A)
    m = len(E)
    nk = len(K_pairs)
    # 1. Maximize sum_e z_e subject to z in [0,1]^E, UnivCFZ_i >= 0 for all i
    nv = m + nk
    c = np.zeros(nv)
    c[:m] = -1.0  # maximize sum z_e
    rows, cols, vals = [], [], []
    for idx, (i, j) in enumerate(E):
        rows.append(i)
        cols.append(idx)
        vals.append(-float(w[j]))
    for pidx, (i, k) in enumerate(K_pairs):
        rows.append(i)
        cols.append(m + pidx)
        vals.append(float(w[k]))
    r = n
    for pidx, pair in enumerate(K_pairs):
        yi = m + pidx
        for e in Gamma[pair]:
            rows.append(r)
            cols.append(e)
            vals.append(1.0)
            rows.append(r)
            cols.append(yi)
            vals.append(-1.0)
            r += 1
    A_ub = csc_matrix((vals, (rows, cols)), shape=(r, nv))
    b_ub = np.zeros(r)
    bounds = [(0.0, 1.0)] * (m + nk)
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
    z_maxsum = res.x[:m] if res.success else None

    # 2. Check max_{z in [0,1]^E, UnivCFZ_i >= 0} min_e z_e (strictly interior z > 0?)
    nv2 = 1 + m + nk
    c2 = np.zeros(nv2)
    c2[0] = -1.0
    rows2 = list(rows)
    cols2 = [col + 1 for col in cols]
    vals2 = list(vals)
    r2 = r
    for idx in range(m):
        rows2.append(r2)
        cols2.append(0)
        vals2.append(1.0)
        rows2.append(r2)
        cols2.append(1 + idx)
        vals2.append(-1.0)
        r2 += 1
    A_ub2 = csc_matrix((vals2, (rows2, cols2)), shape=(r2, nv2))
    b_ub2 = np.zeros(r2)
    bounds2 = [(0.0, 1.0)] * nv2
    res2 = linprog(c2, A_ub=A_ub2, b_ub=b_ub2, bounds=bounds2, method="highs")
    min_z_interior = float(res2.x[0]) if res2.success else 0.0
    z_int = res2.x[1 : 1 + m] if res2.success else None
    return z_maxsum, min_z_interior, z_int


def exact_verify_saddle(
    A: list[list[int]],
    w_int: list[int],
    z_frac: list[Fraction],
    p_frac: list[Fraction],
    f_frac: dict[tuple[tuple[int, int], tuple[int, int]], Fraction],
) -> tuple[bool, str]:
    n, E, e_idx, e1, e0, Gamma, K_pairs = build_struct(A)
    wf = [Fraction(x) for x in w_int]
    # 1. Check primal: z >= 0, not all zero, UnivCFZ_i(A, z; w) >= 0 for all i
    if any(x < 0 or x > 1 for x in z_frac) or sum(z_frac, Fraction(0)) <= 0:
        return False, "invalid z"
    pvals = []
    for i in range(n):
        pos = Fraction(0)
        for j in range(n):
            if (i, j) in e_idx:
                pos += wf[j] * z_frac[e_idx[(i, j)]]
        neg = Fraction(0)
        for k in range(n):
            if A[i][k] == 1:
                continue
            g = Gamma[(i, k)]
            if g:
                neg += wf[k] * max(z_frac[e] for e in g)
        pvals.append(pos - neg)
    if min(pvals) < 0:
        return False, f"primal min < 0: {min(pvals)}"
    if min(pvals) > 0:
        return False, f"COUNTEREXAMPLE! primal min > 0: {min(pvals)}"

    # 2. Check dual: p >= 0, sum p == 1, flow caps & edge coverage >= p_i w_j
    if any(x < 0 for x in p_frac) or sum(p_frac, Fraction(0)) != Fraction(1):
        return False, f"p not in simplex: sum={sum(p_frac, Fraction(0))}"
    supply_used: dict[tuple[int, int], Fraction] = {}
    inflow: dict[tuple[int, int], Fraction] = {}
    for (pair, edge), amt in f_frac.items():
        if amt < 0:
            return False, "negative flow"
        if pair not in Gamma or e_idx.get(edge) not in Gamma[pair]:
            return False, f"illegal flow {pair}->{edge}"
        supply_used[pair] = supply_used.get(pair, Fraction(0)) + amt
        inflow[edge] = inflow.get(edge, Fraction(0)) + amt
    for (i, k), used in supply_used.items():
        if used > p_frac[i] * wf[k]:
            return False, f"cap exceeded at {(i,k)}: {used} > {p_frac[i]*wf[k]}"
    for i, j in E:
        if inflow.get((i, j), Fraction(0)) < p_frac[i] * wf[j]:
            return False, f"edge {(i,j)} undercovered: {inflow.get((i,j), Fraction(0))} < {p_frac[i]*wf[j]}"
    return True, "EXACT_SADDLE_OK"


def rationalize_saddle(A: list[list[int]], w_int: list[int], z_flt: np.ndarray, p_flt: np.ndarray, f_flt: dict):
    """Attempt exact rational reconstruction (exact Fraction saddle check!) using increasing denominator bounds."""
    n, E, e_idx, e1, e0, Gamma, K_pairs = build_struct(A)
    mx = float(np.max(z_flt))
    if mx <= 1e-12:
        return None
    zn = z_flt / mx
    for max_den in (12, 60, 360, 2520, 10000, 100000):
        zf = [Fraction(float(x)).limit_denominator(max_den) if x > 1e-9 else Fraction(0) for x in zn]
        pf = [Fraction(float(x)).limit_denominator(max_den) if x > 1e-9 else Fraction(0) for x in p_flt]
        sp = sum(pf, Fraction(0))
        if sp == 0:
            continue
        pf = [x / sp for x in pf]
        ff = {}
        for k, v in f_flt.items():
            if v > 1e-9:
                ff[k] = Fraction(float(v)).limit_denominator(max_den * 10)
        ok, msg = exact_verify_saddle(A, w_int, zf, pf, ff)
        if ok:
            return zf, pf, ff
    # Fallback: exact sympy rational simplex / exact dual LP using p_frac fixed!
    # Often flow floats have tiny rounding errors; re-solve flow cleanly with exact scaling via sympy or exact LP!
    return try_exact_sympy_saddle(A, w_int, zn, p_flt)


def try_exact_sympy_saddle(A: list[list[int]], w_int: list[int], zn: np.ndarray, p_flt: np.ndarray):
    """Clean exact reconstruction: round p* and z* cleanly, then verify/solve exact flow via exact rational network max-flow (Edmonds-Karp in Fraction!)."""
    n, E, e_idx, e1, e0, Gamma, K_pairs = build_struct(A)
    wf = [Fraction(x) for x in w_int]
    for max_den in (24, 120, 840, 10000, 1000000):
        zf = [Fraction(float(x)).limit_denominator(max_den) if x > 1e-9 else Fraction(0) for x in zn]
        # Verify primal first
        pvals = []
        for i in range(n):
            pos = sum((wf[j] * zf[e_idx[(i, j)]] for j in range(n) if (i, j) in e_idx), Fraction(0))
            neg = sum((wf[k] * max(zf[e] for e in Gamma[(i, k)]) for k in range(n) if A[i][k] == 0 and Gamma[(i, k)]), Fraction(0))
            pvals.append(pos - neg)
        if min(pvals) != 0:
            continue
        pf = [Fraction(float(x)).limit_denominator(max_den) if x > 1e-9 else Fraction(0) for x in p_flt]
        sp = sum(pf, Fraction(0))
        if sp == 0:
            continue
        pf = [x / sp for x in pf]
        # Exact Fraction max-flow from supply nodes K_pairs (cap p_i w_k) to demand nodes E (cap p_i w_j)!
        ff = solve_exact_bipartite_flow(A, wf, pf, E, Gamma, K_pairs)
        if ff is not None:
            ok, _ = exact_verify_saddle(A, w_int, zf, pf, ff)
            if ok:
                return zf, pf, ff
    return None


def solve_exact_bipartite_flow(A, wf: list[Fraction], pf: list[Fraction], E, Gamma, K_pairs):
    """Exact Fraction Edmonds-Karp max-flow checking if supply {(u,k): p_u w_k} covers demand {(i,j) in E: p_i w_j}."""
    # Nodes: 0 = SRC, 1..nk = supply pairs, nk+1..nk+m = demand edges, nk+m+1 = SNK
    nk = len(K_pairs)
    m = len(E)
    SRC = 0
    SNK = nk + m + 1
    N = SNK + 1
    adj: list[dict[int, Fraction]] = [{} for _ in range(N)]

    def add_edge(u: int, v: int, cap: Fraction):
        if cap <= 0:
            return
        adj[u][v] = adj[u].get(v, Fraction(0)) + cap
        adj[v].setdefault(u, Fraction(0))

    total_demand = Fraction(0)
    for pidx, (i, k) in enumerate(K_pairs):
        cap = pf[i] * wf[k]
        if cap > 0:
            add_edge(SRC, 1 + pidx, cap)
            for e in Gamma[(i, k)]:
                add_edge(1 + pidx, 1 + nk + e, cap)
    for e_i, (i, j) in enumerate(E):
        dem = pf[i] * wf[j]
        if dem > 0:
            add_edge(1 + nk + e_i, SNK, dem)
            total_demand += dem

    flow_total = Fraction(0)
    while True:
        parent = [-1] * N
        parent[SRC] = SRC
        q = [SRC]
        for u in q:
            if u == SNK:
                break
            for v, cap in adj[u].items():
                if parent[v] == -1 and cap > 0:
                    parent[v] = u
                    q.append(v)
        if parent[SNK] == -1:
            break
        aug = None
        v = SNK
        while v != SRC:
            u = parent[v]
            c_uv = adj[u][v]
            if aug is None or c_uv < aug:
                aug = c_uv
            v = u
        assert aug is not None and aug > 0
        v = SNK
        while v != SRC:
            u = parent[v]
            adj[u][v] -= aug
            adj[v][u] += aug
            v = u
        flow_total += aug

    if flow_total < total_demand:
        return None
    # Extract flow on bipartite edges
    ff: dict[tuple[tuple[int, int], tuple[int, int]], Fraction] = {}
    for pidx, pair in enumerate(K_pairs):
        u_node = 1 + pidx
        for e_i in Gamma[pair]:
            v_node = 1 + nk + e_i
            used = adj[v_node].get(u_node, Fraction(0))
            if used > 0:
                ff[(pair, E[e_i])] = used
    return ff


def analyze_support_subdigraph(A: list[list[int]], supp: list[int]) -> dict:
    """Analyze induced subdigraph A[supp]: strongly connected? Eulerian (admits positive circulation)? digons/C3/C4?"""
    k = len(supp)
    if k == 0:
        return {"size": 0, "sc": False, "eulerian_circ": False, "digons": 0, "c3": 0, "c4": 0}
    sub = [[A[u][v] for v in supp] for u in supp]
    # Strongly connected
    sc = True
    for s in range(k):
        seen = {s}
        q = [s]
        for u in q:
            for v in range(k):
                if u != v and sub[u][v] and v not in seen:
                    seen.add(v)
                    q.append(v)
        if len(seen) < k:
            sc = False
            break
    # Strictly positive circulation on off-diagonal arcs touching EVERY vertex of supp?
    arcs = [(u, v) for u in range(k) for v in range(k) if u != v and sub[u][v]]
    eulerian_circ = False
    if k == 1:
        eulerian_circ = True
    elif arcs:
        # Check if there exists f >= 0 on arcs with in_flow(v) == out_flow(v) >= 1 for all v in 0..k-1
        na = len(arcs)
        A_eq = np.zeros((k, na))
        A_ub = np.zeros((k, na))
        for idx, (u, v) in enumerate(arcs):
            A_eq[u, idx] += 1.0
            A_eq[v, idx] -= 1.0
            A_ub[u, idx] -= 1.0
        res = linprog(
            np.ones(na),
            A_ub=A_ub,
            b_ub=-np.ones(k),
            A_eq=A_eq,
            b_eq=np.zeros(k),
            bounds=[(0.0, None)] * na,
            method="highs",
        )
        eulerian_circ = bool(res.success)

    digons = sum(1 for i in range(k) for j in range(i + 1, k) if sub[i][j] and sub[j][i])
    c3 = sum(
        1
        for i in range(k)
        for j in range(i + 1, k)
        for m in range(i + 1, k)
        if j != m and sub[i][j] and sub[j][m] and sub[m][i]
    )
    c4 = sum(
        1
        for i in range(k)
        for j in range(i + 1, k)
        for m in range(i + 1, k)
        for r in range(i + 1, k)
        if len({i, j, m, r}) == 4 and sub[i][j] and sub[j][m] and sub[m][r] and sub[r][i]
    )
    return {
        "size": k,
        "verts": supp,
        "sc": sc,
        "eulerian_circ": eulerian_circ,
        "digons": digons,
        "c3": c3,
        "c4": c4,
        "arcs": len(arcs),
    }


def find_min_dual_support(A: list[list[int]], w_int: list[int]):
    """Find the MINIMUM-SIZE subset S of V supporting a valid dual p* certifying V_nondeg(A, w) <= 0!"""
    n = len(A)
    wf = [float(x) for x in w_int]
    for sz in range(1, n + 1):
        for comb in itertools.combinations(range(n), sz):
            val, z, p, flows = solve_primal_dual(A, wf, mode="simplex", active_rows=list(comb))
            if val <= 1e-8 and p is not None:
                return list(comb), p, flows
    return None, None, None


# ---------------------------------------------------------------------------
# Graph Builders (n = 3..8)
# ---------------------------------------------------------------------------


def make_refl(adj: list[list[int]]) -> list[list[int]]:
    n = len(adj)
    return [[1 if i == j else adj[i][j] for j in range(n)] for i in range(n)]


def build_circ(n: int, steps: list[int]) -> list[list[int]]:
    A = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for i in range(n):
        for s in steps:
            A[i][(i + s) % n] = 1
    return A


def build_obs6() -> list[list[int]]:
    A = [[1 if i == j else 0 for j in range(6)] for i in range(6)]
    for i, outs in enumerate([[4, 5], [0, 3], [0, 1], [0, 2, 5], [1, 2, 3], [1, 2, 4]]):
        for j in outs:
            A[i][j] = 1
    return A


def transpose_m(A: list[list[int]]) -> list[list[int]]:
    n = len(A)
    return [[A[j][i] for j in range(n)] for i in range(n)]


def build_paley7() -> list[list[int]]:
    return build_circ(7, [1, 2, 4])


def build_g6_bip() -> list[list[int]]:
    A = [[1 if i == j else 0 for j in range(6)] for i in range(6)]
    for h in range(3):
        A[h][3 + h] = 1
        A[h][3 + (h + 1) % 3] = 1
        A[3 + (h + 2) % 3][h] = 1
    return A


def build_g8_marc() -> list[list[int]]:
    raw = [
        [0, 0, 1, 0, 0, 0, 0, 0],
        [0, 0, 0, 1, 0, 0, 1, 0],
        [0, 1, 0, 0, 1, 0, 0, 0],
        [1, 0, 0, 0, 0, 0, 1, 0],
        [0, 1, 0, 1, 0, 0, 1, 1],
        [1, 1, 1, 1, 0, 0, 0, 0],
        [1, 0, 0, 0, 0, 0, 0, 1],
        [1, 0, 0, 0, 0, 1, 0, 0],
    ]
    return make_refl(raw)


def refl_blowup(base: list[list[int]], fibers: list[list[list[int]]]) -> list[list[int]]:
    offsets = []
    tot = 0
    for f in fibers:
        offsets.append(tot)
        tot += len(f)
    A = [[0] * tot for _ in range(tot)]
    nb = len(base)
    for i in range(nb):
        fi = len(fibers[i])
        oi = offsets[i]
        for a in range(fi):
            for b in range(fi):
                A[oi + a][oi + b] = fibers[i][a][b]
        for j in range(nb):
            if i != j and base[i][j]:
                fj = len(fibers[j])
                oj = offsets[j]
                for a in range(fi):
                    for b in range(fj):
                        A[oi + a][oj + b] = 1
    return A


def build_t4_sc() -> list[list[int]]:
    # Unique strongly connected tournament on 4 vertices (diam 3: 0->1->2->3->0, 0->2, 1->3? wait: 0->1,1->2,2->3,3->0, 2->0, 3->1)
    # Check: 0->1->2->0 (C3), 1->2->3->1 (C3), 3->0, 0->1->2->3 (diam=3!)
    A = [[1 if i == j else 0 for j in range(4)] for i in range(4)]
    for u, v in [(0, 1), (1, 2), (2, 3), (3, 0), (2, 0), (3, 1)]:
        A[u][v] = 1
    return A


def build_t8_nearreg() -> list[list[int]]:
    # Strongly connected near-regular tournament on 8 vertices (diam 2)
    A = [[1 if i == j else 0 for j in range(8)] for i in range(8)]
    for i in range(8):
        for j in range(i + 1, 8):
            d = (j - i) % 8
            if d < 4 or (d == 4 and i < 4):
                A[i][j] = 1
            else:
                A[j][i] = 1
    return A


def main():
    t0 = time.time()
    rng = random.Random(20270302)

    I1 = [[1]]
    K2 = [[1, 1], [1, 1]]
    T2 = [[1, 1], [0, 1]]
    C3 = build_circ(3, [1])
    C4 = build_circ(4, [1])
    C5 = build_circ(5, [1])
    C6 = build_circ(6, [1])
    T5 = build_circ(5, [1, 2])
    obs6 = build_obs6()
    obs6_op = transpose_m(obs6)
    P7 = build_paley7()
    C7_12 = build_circ(7, [1, 2])
    G6 = build_g6_bip()
    G8 = build_g8_marc()
    T4 = build_t4_sc()
    T8 = build_t8_nearreg()

    # Add digon-rich & oriented-with-C3 structured graphs on n = 4..8
    def add_dig(M, pairs):
        X = [row[:] for row in M]
        for u, v in pairs:
            X[u][v] = X[v][u] = 1
        return X

    C3_K2 = refl_blowup(C3, [K2, I1, I1])  # n=4, 1 digon, 2 C3
    C4_K2 = refl_blowup(C4, [K2, I1, I1, I1])  # n=5, 1 digon, C3-free? no, K2 is digon
    C5_C3_orient = [row[:] for row in C5]
    C5_C3_orient[2][0] = 1  # C5 + chord creating C3 (0->1->2->0), oriented!
    C6_C3_orient = build_circ(6, [1, 2])  # oriented with C3 (0->2->4->0)!
    C6_dig = build_circ(6, [1, 5, 2])  # digon-rich + C3!
    C8_dig = build_circ(8, [1, 7, 2, 3])  # digon-rich + C3 on n=8!
    T5_1dig = add_dig(T5, [(0, 1)])
    obs6op_1dig = add_dig(obs6_op, [(0, 4)])
    obs6op_3dig = add_dig(obs6_op, [(0, 4), (1, 3), (2, 5)])
    G6_1dig = add_dig(G6, [(0, 3)])
    G8_1dig = add_dig(G8, [(0, 2)])
    C7_123 = build_circ(7, [1, 2, 3])  # regular tournament T7 (non-Paley)

    # Census benchmark instances: (name, family, A, w_list)
    cases = [
        # --- Tournaments n = 3..8 ---
        ("C3_unif", "tournament", C3, [1, 1, 1]),
        ("C3_asym", "tournament", C3, [1, 2, 5]),
        ("T4_sc_unif", "tournament", T4, [1, 1, 1, 1]),
        ("T4_sc_asym", "tournament", T4, [1, 2, 3, 5]),
        ("T5_unif", "tournament", T5, [1, 1, 1, 1, 1]),
        ("T5_asym", "tournament", T5, [1, 2, 4, 3, 5]),
        ("obs6_unif", "tournament", obs6, [1, 1, 1, 1, 1, 1]),
        ("obs6_w14", "tournament", obs6, [14, 9, 4, 3, 11, 4]),
        ("obs6op_unif", "tournament", obs6_op, [1, 1, 1, 1, 1, 1]),
        ("obs6op_w14", "tournament", obs6_op, [14, 9, 4, 3, 11, 4]),
        ("Paley7_unif", "tournament", P7, [1] * 7),
        ("Paley7_asym", "tournament", P7, [1, 2, 3, 5, 7, 11, 13]),
        ("CircT7_unif", "tournament", C7_123, [1] * 7),
        ("NearRegT8_unif", "tournament", T8, [1] * 8),
        ("obs6op[C3,1^5]_unif", "tournament", refl_blowup(obs6_op, [C3, I1, I1, I1, I1, I1]), [1] * 8),
        # --- Oriented with C3 (non-tournament) n = 5..8 ---
        ("C5+chord_unif", "oriented_c3", C5_C3_orient, [1] * 5),
        ("C5+chord_asym", "oriented_c3", C5_C3_orient, [3, 1, 4, 2, 5]),
        ("C6(1,2)_unif", "oriented_c3", C6_C3_orient, [1] * 6),
        ("C6(1,2)_asym", "oriented_c3", C6_C3_orient, [1, 3, 2, 5, 4, 6]),
        ("C8(1,2,3)_unif", "oriented_c3", build_circ(8, [1, 2, 3]), [1] * 8),
        # --- Digon-rich n = 4..8 ---
        ("C3[K2,1,1]_unif", "digon_rich", C3_K2, [1] * 4),
        ("C3[K2,1,1]_asym", "digon_rich", C3_K2, [1, 3, 2, 5]),
        ("C4[K2,1^3]_unif", "digon_rich", C4_K2, [1] * 5),
        ("T5+1dig_unif", "digon_rich", T5_1dig, [1] * 5),
        ("obs6op+1dig_unif", "digon_rich", obs6op_1dig, [1] * 6),
        ("obs6op+3dig_unif", "digon_rich", obs6op_3dig, [1] * 6),
        ("C6(1,5,2)_unif", "digon_rich", C6_dig, [1] * 6),
        ("G6_bip+1dig_unif", "digon_rich", G6_1dig, [1] * 6),
        ("G8_marc+1dig_w", "digon_rich", G8_1dig, [13, 20, 20, 4, 1, 1, 11, 11]),
        ("C8(1,7,2,3)_unif", "digon_rich", C8_dig, [1] * 8),
        # --- C3-free n = 4..8 ---
        ("C4_unif", "c3_free", C4, [1] * 4),
        ("C4_asym", "c3_free", C4, [3, 7, 1, 6]),
        ("C5_unif", "c3_free", C5, [1] * 5),
        ("C6_unif", "c3_free", C6, [1] * 6),
        ("C7(1,2)_unif", "c3_free", C7_12, [1] * 7),
        ("C7(1,2)_w27", "c3_free", C7_12, [1, 10, 1, 1, 8, 2, 4]),
        ("G6_bip_unif", "c3_free", G6, [1] * 6),
        ("G6_bip_w333111", "c3_free", G6, [3, 3, 3, 1, 1, 1]),
        ("G8_marc_unif", "c3_free", G8, [1] * 8),
        ("G8_marc_w81", "c3_free", G8, [13, 20, 20, 4, 1, 1, 11, 11]),
    ]

    # Also add 30 random graphs (n = 4..8 across tournament/oriented_c3/digon_rich) with uniform w to get broad statistics!
    for idx_r in range(30):
        nn = [4, 5, 6, 7, 8][idx_r % 5]
        fam = ["tournament", "oriented_c3", "digon_rich"][idx_r % 3]
        A_r = [[1 if i == j else 0 for j in range(nn)] for i in range(nn)]
        for i in range(nn):
            for j in range(i + 1, nn):
                r = rng.random()
                if fam == "tournament":
                    if r < 0.5:
                        A_r[i][j] = 1
                    else:
                        A_r[j][i] = 1
                elif fam == "oriented_c3":
                    if r < 0.35:
                        A_r[i][j] = 1
                    elif r < 0.70:
                        A_r[j][i] = 1
                else:
                    if r < 0.25:
                        A_r[i][j] = A_r[j][i] = 1
                    elif r < 0.55:
                        A_r[i][j] = 1
                    elif r < 0.85:
                        A_r[j][i] = 1
        cases.append((f"rand_{fam}_n{nn}_{idx_r}", fam, A_r, [1] * nn))

    print("=" * 105, flush=True)
    print("W3-M1-RED TASK 2: EXACT BOUNDARY & NONTRIVIAL TIGHT EQUALITY-CASE CENSUS (n = 3..8)", flush=True)
    print("=" * 105, flush=True)

    census = []
    exact_saddles = []
    tight_count = 0
    strict_gap_count = 0
    interior_z_tight = 0

    for name, fam, A, w_int in cases:
        n, E, e_idx, e1, e0, Gamma, K_pairs = build_struct(A)
        wf = [float(x) for x in w_int]
        v_nd, z_nd, p_nd, f_nd = solve_primal_dual(A, wf, mode="simplex")
        v_ag, _, _, _ = solve_primal_dual(A, wf, mode="ageb")

        is_tight = abs(v_nd) < 1e-7
        rec = {
            "name": name,
            "family": fam,
            "n": n,
            "m_compat": len(E),
            "w": w_int,
            "v_nondeg": round(v_nd, 8),
            "v_ageb": round(v_ag, 8),
            "is_tight": is_tight,
        }

        if is_tight:
            tight_count += 1
            z_maxsum, min_z_int, z_int = solve_max_support_z_at_zero(A, wf)
            z_use = z_int if (min_z_int > 1e-7 and z_int is not None) else (z_maxsum if z_maxsum is not None else z_nd)
            has_interior_z = bool(min_z_int > 1e-7)
            if has_interior_z:
                interior_z_tight += 1

            # Find minimum dual support size!
            min_supp, p_min, f_min = find_min_dual_support(A, w_int)
            p_use = p_min if p_min is not None else p_nd
            f_use = f_min if f_min is not None else f_nd
            supp = [i for i in range(n) if p_use[i] > 1e-8]
            supp_info = analyze_support_subdigraph(A, supp)

            # Also analyze full LP dual support (from unrestricted LP)
            supp_full = [i for i in range(n) if p_nd[i] > 1e-8]
            supp_full_info = analyze_support_subdigraph(A, supp_full)

            # Exact rational saddle reconstruction (only for named cases, plus first few random tight)
            exact_ok = False
            exact_data = None
            if not name.startswith("rand_") or len(exact_saddles) < 25:
                rat = rationalize_saddle(A, w_int, z_use, p_use, f_use)
                if rat is not None:
                    zf, pf, ff = rat
                    exact_ok = True
                    nz_levels = sorted({v for v in zf if v > 0})
                    uses_e0 = any(zf[idx] > 0 for idx in e0)
                    exact_data = {
                        "name": name,
                        "family": fam,
                        "n": n,
                        "A": A,
                        "w": w_int,
                        "z_nonzero": {f"{E[idx][0]},{E[idx][1]}": [v.numerator, v.denominator] for idx, v in enumerate(zf) if v > 0},
                        "p": [[v.numerator, v.denominator] for v in pf],
                        "flows": {f"{p0},{p1}->{e0_},{e1_}": [v.numerator, v.denominator] for ((p0, p1), (e0_, e1_)), v in ff.items()},
                        "distinct_nz_levels": [str(v) for v in nz_levels],
                        "uses_non_edges": uses_e0,
                        "has_interior_z": has_interior_z,
                        "min_supp_info": supp_info,
                    }
                    exact_saddles.append(exact_data)

            rec.update({
                "has_interior_z": has_interior_z,
                "z_maxsum_supp": int(np.sum(z_use > 1e-7)) if z_use is not None else 0,
                "min_dual_supp": supp_info,
                "lp_dual_supp": supp_full_info,
                "exact_saddle_verified": exact_ok,
            })
            if not name.startswith("rand_"):
                print(
                    f"  [TIGHT] {name:20s} ({fam:11s}, n={n}): V_ag={v_ag:+.4f} | intZ={'YES' if has_interior_z else 'no ':3s} "
                    f"suppZ={rec['z_maxsum_supp']:2d}/{len(E):2d} | |p*|_min={supp_info['size']} "
                    f"(SC={str(supp_info['sc'])[0]}, Eul={str(supp_info['eulerian_circ'])[0]}, dig={supp_info['digons']}, C3={supp_info['c3']}, C4={supp_info['c4']}) "
                    f"| exact={'PASS' if exact_ok else 'fail'}",
                    flush=True,
                )
        else:
            strict_gap_count += 1
            supp_full = [i for i in range(n) if p_nd[i] > 1e-8]
            supp_full_info = analyze_support_subdigraph(A, supp_full)
            rec["lp_dual_supp"] = supp_full_info
            if not name.startswith("rand_"):
                print(
                    f"  [GAP  ] {name:20s} ({fam:11s}, n={n}): V_nd={v_nd:+.6f} | V_ag={v_ag:+.4f} | "
                    f"|p*|={supp_full_info['size']} (SC={str(supp_full_info['sc'])[0]}, Eul={str(supp_full_info['eulerian_circ'])[0]})",
                    flush=True,
                )
        census.append(rec)

    # Summarize structural patterns on tight cases!
    tight_recs = [r for r in census if r["is_tight"]]
    sc_cnt = sum(1 for r in tight_recs if r["min_dual_supp"]["sc"])
    eul_cnt = sum(1 for r in tight_recs if r["min_dual_supp"]["eulerian_circ"])
    non_sc = [r["name"] for r in tight_recs if not r["min_dual_supp"]["sc"]]
    non_eul = [r["name"] for r in tight_recs if not r["min_dual_supp"]["eulerian_circ"]]
    size_hist: dict[int, int] = {}
    for r in tight_recs:
        sz = r["min_dual_supp"]["size"]
        size_hist[sz] = size_hist.get(sz, 0) + 1

    print("\n" + "=" * 105, flush=True)
    print(f"TASK 2 SUMMARY ({time.time()-t0:.1f}s):", flush=True)
    print(f"  Total instances: {len(census)} | Tight (V_nondeg=0): {tight_count} (full-interior z>0: {interior_z_tight}) | Strict gap (<0): {strict_gap_count}", flush=True)
    print(f"  Min-support dual A[supp(p*)]: SC={sc_cnt}/{tight_count} | Eulerian-circ={eul_cnt}/{tight_count}", flush=True)
    print(f"  |supp(p*)|_min histogram: {dict(sorted(size_hist.items()))}", flush=True)
    if non_sc:
        print(f"  Non-SC min-supports: {non_sc[:10]}", flush=True)
    if non_eul:
        print(f"  Non-Eulerian min-supports: {non_eul[:10]}", flush=True)
    print(f"  Exact Fraction-verified saddle pairs extracted: {len(exact_saddles)}", flush=True)
    print("=" * 105, flush=True)

    with open(OUT_JSON, "w") as f:
        json.dump(
            {
                "summary": {
                    "total": len(census),
                    "tight": tight_count,
                    "interior_z_tight": interior_z_tight,
                    "strict_gap": strict_gap_count,
                    "min_supp_sc": sc_cnt,
                    "min_supp_eulerian": eul_cnt,
                    "size_hist": size_hist,
                    "non_sc_names": non_sc,
                    "non_eul_names": non_eul,
                    "exact_saddles_count": len(exact_saddles),
                },
                "census": census,
                "exact_saddles": exact_saddles,
            },
            f,
            indent=2,
        )
    print(f"Saved -> {OUT_JSON}", flush=True)


if __name__ == "__main__":
    main()
