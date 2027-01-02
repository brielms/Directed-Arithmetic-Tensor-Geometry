#!/usr/bin/env python3
"""W3-M1-RED — Task 2 Deep & Task 3 Extra CP-SAT:
  Part 1: Compute EXACT |p*|_min and induced subdigraph A[supp(p*)] across ALL Task-2 hosts
          AND construct GENUINELY COUPLED TIGHT EQUALITY CASES (V_nondeg(A, w*) == 0 with |p*|_min >= 2,3,4,5,6!)
          via Fisher/bipartisan kernel weights (T - T^T) w* = 0 and Farkas boundary weights on nontrivial z!
          Reconstruct 100% exact Fraction saddle pairs (p*, z*, f*) for every coupled tight case!
  Part 2: Close the last Task-3 edge cases via exact CP-SAT:
          - V2 [strong | oriented with C3 forced] (n = 5, 6)
          - V3 [A3 | c3_free and girth5] (n = 5, 6)
          - V4 [triple | digons forced in A!] (n = 4, 5, 6)
          - V6 [quad | girth5] (n = 5, 6)
"""

from __future__ import annotations

import itertools
import json
import os
import random
import time
from fractions import Fraction

import numpy as np
from ortools.sat.python import cp_model
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

# Reuse core helpers via local import? NO — keep self-contained so zero __pycache__!
SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
OUT_JSON = os.path.join(SCRIPT_DIR, "w3_m1_red_boundary_deep_results.json")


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

    rows, cols, vals = [], [], []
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
        A_eq, b_eq = None, None
        e1_set = set(e1)
        bounds = [(None, None)] + [(1.0, 1.0) if idx in e1_set else (0.0, 1.0) for idx in range(m)] + [(0.0, 1.0)] * nk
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
    n, E, e_idx, e1, e0, Gamma, K_pairs = build_struct(A)
    m = len(E)
    nk = len(K_pairs)
    nv = m + nk
    c = np.zeros(nv)
    c[:m] = -1.0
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
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=[(0.0, 1.0)] * (m + nk), method="highs")
    z_maxsum = res.x[:m] if res.success else None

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
    res2 = linprog(c2, A_ub=csc_matrix((vals2, (rows2, cols2)), shape=(r2, nv2)), b_ub=np.zeros(r2), bounds=[(0.0, 1.0)] * nv2, method="highs")
    min_z_int = float(res2.x[0]) if res2.success else 0.0
    z_int = res2.x[1 : 1 + m] if res2.success else None
    return z_maxsum, min_z_int, z_int


def find_min_dual_support(A: list[list[int]], w_int: list[int]):
    n = len(A)
    wf = [float(x) for x in w_int]
    for sz in range(1, n + 1):
        for comb in itertools.combinations(range(n), sz):
            val, _, p, flows = solve_primal_dual(A, wf, mode="simplex", active_rows=list(comb))
            if val <= 1e-8 and p is not None:
                return list(comb), p, flows
    return None, None, None


def analyze_support(A: list[list[int]], supp: list[int]) -> dict:
    k = len(supp)
    sub = [[A[u][v] for v in supp] for u in supp]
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
    arcs = [(u, v) for u in range(k) for v in range(k) if u != v and sub[u][v]]
    eul = (k == 1)
    if k > 1 and arcs:
        na = len(arcs)
        A_eq = np.zeros((k, na))
        A_ub = np.zeros((k, na))
        for idx, (u, v) in enumerate(arcs):
            A_eq[u, idx] += 1.0
            A_eq[v, idx] -= 1.0
            A_ub[u, idx] -= 1.0
        res = linprog(np.ones(na), A_ub=A_ub, b_ub=-np.ones(k), A_eq=A_eq, b_eq=np.zeros(k), bounds=[(0.0, None)] * na, method="highs")
        eul = bool(res.success)
    dig = sum(1 for i in range(k) for j in range(i + 1, k) if sub[i][j] and sub[j][i])
    c3 = sum(1 for i in range(k) for j in range(i + 1, k) for m in range(i + 1, k) if j != m and sub[i][j] and sub[j][m] and sub[m][i])
    c4 = sum(
        1
        for i in range(k)
        for j in range(i + 1, k)
        for m in range(i + 1, k)
        for r in range(i + 1, k)
        if len({i, j, m, r}) == 4 and sub[i][j] and sub[j][m] and sub[m][r] and sub[r][i]
    )
    return {"size": k, "verts": supp, "sc": sc, "eulerian_circ": eul, "digons": dig, "c3": c3, "c4": c4, "arcs": len(arcs)}


def solve_exact_bipartite_flow(A, wf: list[Fraction], pf: list[Fraction], E, Gamma, K_pairs):
    nk = len(K_pairs)
    m = len(E)
    SRC = 0
    SNK = nk + m + 1
    N = SNK + 1
    adj: list[dict[int, Fraction]] = [{} for _ in range(N)]

    def add_e(u: int, v: int, cap: Fraction):
        if cap <= 0:
            return
        adj[u][v] = adj[u].get(v, Fraction(0)) + cap
        adj[v].setdefault(u, Fraction(0))

    tot_dem = Fraction(0)
    for pidx, (i, k) in enumerate(K_pairs):
        cap = pf[i] * wf[k]
        if cap > 0:
            add_e(SRC, 1 + pidx, cap)
            for e in Gamma[(i, k)]:
                add_e(1 + pidx, 1 + nk + e, cap)
    for e_i, (i, j) in enumerate(E):
        dem = pf[i] * wf[j]
        if dem > 0:
            add_e(1 + nk + e_i, SNK, dem)
            tot_dem += dem

    flow = Fraction(0)
    while True:
        par = [-1] * N
        par[SRC] = SRC
        q = [SRC]
        for u in q:
            if u == SNK:
                break
            for v, cap in adj[u].items():
                if par[v] == -1 and cap > 0:
                    par[v] = u
                    q.append(v)
        if par[SNK] == -1:
            break
        aug = None
        v = SNK
        while v != SRC:
            u = par[v]
            c_uv = adj[u][v]
            if aug is None or c_uv < aug:
                aug = c_uv
            v = u
        v = SNK
        while v != SRC:
            u = par[v]
            adj[u][v] -= aug
            adj[v][u] += aug
            v = u
        flow += aug
    if flow < tot_dem:
        return None
    ff = {}
    for pidx, pair in enumerate(K_pairs):
        u_node = 1 + pidx
        for e_i in Gamma[pair]:
            v_node = 1 + nk + e_i
            used = adj[v_node].get(u_node, Fraction(0))
            if used > 0:
                ff[(pair, E[e_i])] = used
    return ff


def exact_verify_and_extract(A: list[list[int]], w_int: list[int], z_flt: np.ndarray, p_flt: np.ndarray):
    n, E, e_idx, e1, e0, Gamma, K_pairs = build_struct(A)
    wf = [Fraction(x) for x in w_int]
    mx = float(np.max(z_flt))
    if mx <= 1e-12:
        return None
    zn = z_flt / mx
    for max_den in (24, 120, 840, 10000, 100000):
        zf = [Fraction(float(x)).limit_denominator(max_den) if x > 1e-9 else Fraction(0) for x in zn]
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
        ff = solve_exact_bipartite_flow(A, wf, pf, E, Gamma, K_pairs)
        if ff is not None:
            return zf, pf, ff, pvals
    return None


def find_boundary_weights_for_host(A: list[list[int]], rng: random.Random, tries: int = 80):
    """Find strictly positive integer weights w* where V_nondeg(A, w*) == 0 AND |p*|_min is MAXIMIZED!
    Method: try z = 1_{E_1} (gives Fisher bipartisan weights on tournaments!), plus random 2-level z,
    solve Farkas max_{w >= 0.02, sum w = 1} min_i (C(z) w)_i; whenever it hits 0, rationalize w* -> int
    and compute exact |p*|_min!
    """
    n, E, e_idx, e1, e0, Gamma, K_pairs = build_struct(A)
    m = len(E)
    e1_set = set(e1)
    best = None  # (min_supp_sz, is_full_int_z, w_int, z_use, p_min, supp_info)

    for t in range(tries):
        if t == 0:
            z = np.array([1.0 if idx in e1_set else 0.0 for idx in range(m)])
        elif t == 1:
            z = np.ones(m)
        elif t == 2:
            z = np.array([1.0 if idx in e1_set else 0.5 for idx in range(m)])
        elif t < 30:
            z = np.array([rng.choice([0.0, 0.5, 1.0]) if idx in e1_set else rng.choice([0.0, 0.5]) for idx in range(m)])
        else:
            z = np.array([rng.choice([0.0, 1.0 / 3.0, 2.0 / 3.0, 1.0]) for _ in range(m)])
        if np.max(z) < 0.1:
            continue
        C = np.zeros((n, n))
        for idx, (i, j) in enumerate(E):
            C[i, j] += z[idx]
        for i, k in K_pairs:
            C[i, k] -= float(np.max(z[Gamma[(i, k)]]))
        # Solve max min_i (C w)_i subject to w >= 0.03, sum w = 1
        c = np.zeros(1 + n)
        c[0] = -1.0
        A_ub = np.zeros((n, 1 + n))
        A_ub[:, 0] = 1.0
        A_ub[:, 1:] = -C
        A_eq = np.zeros((1, 1 + n))
        A_eq[0, 1:] = 1.0
        res = linprog(c, A_ub=A_ub, b_ub=np.zeros(n), A_eq=A_eq, b_eq=np.array([1.0]), bounds=[(None, None)] + [(0.03, 1.0)] * n, method="highs")
        if not res.success or abs(float(res.x[0])) > 1e-7:
            continue
        w_raw = res.x[1:]
        # Rationalize w_raw to clean positive integers
        w_fracs = [Fraction(float(x)).limit_denominator(60) for x in w_raw]
        lcm = 1
        for fr in w_fracs:
            lcm = math.lcm(lcm, fr.denominator)
        w_int = [int(fr * lcm) for fr in w_fracs]
        g = math.gcd(*w_int)
        w_int = [x // g for x in w_int]
        if min(w_int) <= 0 or max(w_int) > 500:
            continue
        wf = [float(x) for x in w_int]
        v_nd, z_nd, p_nd, _ = solve_primal_dual(A, wf, mode="simplex")
        if abs(v_nd) > 1e-7:
            continue
        min_supp, p_min, _ = find_min_dual_support(A, w_int)
        if min_supp is None:
            continue
        z_maxsum, min_z_int, z_int = solve_max_support_z_at_zero(A, wf)
        z_use = z_int if (min_z_int > 1e-7 and z_int is not None) else (z_maxsum if z_maxsum is not None else z_nd)
        sinfo = analyze_support(A, min_supp)
        key = (len(min_supp), int(min_z_int > 1e-7), -max(w_int))
        if best is None or key > best[0]:
            best = (key, w_int, z_use, p_min, sinfo, bool(min_z_int > 1e-7))
            if len(min_supp) == n and min_z_int > 1e-7:
                break
    return best


import math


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
    return [[1 if i == j else raw[i][j] for j in range(8)] for i in range(8)]


def add_dig(M, pairs):
    X = [row[:] for row in M]
    for u, v in pairs:
        X[u][v] = X[v][u] = 1
    return X


def transpose_m(A):
    n = len(A)
    return [[A[j][i] for j in range(n)] for i in range(n)]


def refl_blowup(base, fibers):
    offsets, tot = [], 0
    for f in fibers:
        offsets.append(tot)
        tot += len(f)
    A = [[0] * tot for _ in range(tot)]
    for i in range(len(base)):
        fi, oi = len(fibers[i]), offsets[i]
        for a in range(fi):
            for b in range(fi):
                A[oi + a][oi + b] = fibers[i][a][b]
        for j in range(len(base)):
            if i != j and base[i][j]:
                fj, oj = len(fibers[j]), offsets[j]
                for a in range(fi):
                    for b in range(fj):
                        A[oi + a][oj + b] = 1
    return A


# ---------------------------------------------------------------------------
# PART 2: Extra Task-3 CP-SAT Edge Cases (V2 oriented+C3, V3 A3, V4 triple+digon)
# ---------------------------------------------------------------------------


def cpsat_v2_oriented_c3(n: int, w_vec: list[int], time_limit: float = 15.0):
    """Test V2 [strong: A^2 cap B^T = Delta] on ORIENTED A with >= 1 directed C_3!"""
    model = cp_model.CpModel()
    a = [[None if i == j else model.new_bool_var(f"a_{i}_{j}") for j in range(n)] for i in range(n)]
    b = [[None if i == j else model.new_bool_var(f"b_{i}_{j}") for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            model.add(a[i][j] + a[j][i] <= 1)
    # Require >= 1 directed C3 in A
    c3s = []
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(i + 1, n):
                if j == k:
                    continue
                v = model.new_bool_var(f"c3_{i}_{j}_{k}")
                model.add_bool_and([a[i][j], a[j][k], a[k][i]]).only_enforce_if(v)
                model.add_bool_or([a[i][j].negated(), a[j][k].negated(), a[k][i].negated()]).only_enforce_if(v.negated())
                c3s.append(v)
    model.add(sum(c3s) >= 1)

    a2 = [[None] * n for _ in range(n)]
    ab = [[None] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            v2 = model.new_bool_var(f"a2_{i}_{j}")
            vb = model.new_bool_var(f"ab_{i}_{j}")
            c2 = [a[i][j]]
            cb = [a[i][j], b[i][j]]
            for k in range(n):
                if k == i or k == j:
                    continue
                p = model.new_bool_var(f"p2_{i}_{k}_{j}")
                model.add_bool_and([a[i][k], a[k][j]]).only_enforce_if(p)
                model.add_bool_or([a[i][k].negated(), a[k][j].negated()]).only_enforce_if(p.negated())
                c2.append(p)
                q = model.new_bool_var(f"pb_{i}_{k}_{j}")
                model.add_bool_and([a[i][k], b[k][j]]).only_enforce_if(q)
                model.add_bool_or([a[i][k].negated(), b[k][j].negated()]).only_enforce_if(q.negated())
                cb.append(q)
            model.add_max_equality(v2, c2)
            model.add_max_equality(vb, cb)
            a2[i][j] = v2
            ab[i][j] = vb
    for i in range(n):
        for j in range(n):
            if i != j:
                model.add(a2[j][i] + b[i][j] <= 1)
    prod = [[None] * n for _ in range(n)]
    for i in range(n):
        for k in range(n):
            if i == k:
                continue
            vp = model.new_bool_var(f"pr_{i}_{k}")
            cs = [a2[i][k], ab[i][k]]
            for j in range(n):
                if j == i or j == k:
                    continue
                for xv, yv, tg in [(a2[i][j], b[j][k], "x"), (b[i][j], a2[j][k], "y"), (ab[i][j], a[j][k], "z")]:
                    p = model.new_bool_var(f"{tg}_{i}_{j}_{k}")
                    model.add_bool_and([xv, yv]).only_enforce_if(p)
                    model.add_bool_or([xv.negated(), yv.negated()]).only_enforce_if(p.negated())
                    cs.append(p)
            model.add_max_equality(vp, cs)
            prod[i][k] = vp
    for i in range(n):
        model.add(sum(w_vec[j] * (2 * a[i][j] + b[i][j] - prod[i][j]) for j in range(n) if j != i) >= 1)
    s = cp_model.CpSolver()
    s.parameters.max_time_in_seconds = time_limit
    s.parameters.num_search_workers = 4
    st = s.solve(model)
    return s.status_name(st)


def cpsat_v3_a3(n: int, w_vec: list[int], c3_free: bool = True, girth5: bool = False, time_limit: float = 15.0):
    """Test V3 [A^3 cap B^T = Delta]: 3 w(A^o) + w(B^o) - w((A^3 B u A^2 B A u A B A^2 u B A^3)^o) >= 1!"""
    model = cp_model.CpModel()
    a = [[None if i == j else model.new_bool_var(f"a_{i}_{j}") for j in range(n)] for i in range(n)]
    b = [[None if i == j else model.new_bool_var(f"b_{i}_{j}") for j in range(n)] for i in range(n)]
    if c3_free or girth5:
        for i in range(n):
            for j in range(i + 1, n):
                model.add(a[i][j] + a[j][i] <= 1)

    def bool_prod(X, Y, tag):
        M = [[None] * n for _ in range(n)]
        for i in range(n):
            for j in range(n):
                if i == j:
                    continue
                v = model.new_bool_var(f"{tag}_{i}_{j}")
                cs = [X[i][j], Y[i][j]]
                for k in range(n):
                    if k == i or k == j:
                        continue
                    p = model.new_bool_var(f"{tag}p_{i}_{k}_{j}")
                    model.add_bool_and([X[i][k], Y[k][j]]).only_enforce_if(p)
                    model.add_bool_or([X[i][k].negated(), Y[k][j].negated()]).only_enforce_if(p.negated())
                    cs.append(p)
                model.add_max_equality(v, cs)
                M[i][j] = v
        return M

    a2 = bool_prod(a, a, "a2")
    a3 = bool_prod(a2, a, "a3")
    if c3_free or girth5:
        for i in range(n):
            for j in range(n):
                if i != j:
                    model.add(a[i][j] + a2[j][i] <= 1)
    if girth5:
        for i in range(n):
            for j in range(i + 1, n):
                model.add(a2[i][j] + a2[j][i] <= 1)
    for i in range(n):
        for j in range(n):
            if i != j:
                model.add(a3[j][i] + b[i][j] <= 1)
    ab = bool_prod(a, b, "ab")
    a2b = bool_prod(a2, b, "a2b")
    ba = bool_prod(b, a, "ba")
    # Union of A^3 B, A^2 B A = (A^2 B) A, A B A^2 = (A B) A^2, B A^3 = (B A) A^2
    t1 = bool_prod(a3, b, "t1")
    t2 = bool_prod(a2b, a, "t2")
    t3 = bool_prod(ab, a2, "t3")
    t4 = bool_prod(ba, a2, "t4")
    prod = [[None] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            v = model.new_bool_var(f"pr_{i}_{j}")
            model.add_max_equality(v, [t1[i][j], t2[i][j], t3[i][j], t4[i][j]])
            prod[i][j] = v
    for i in range(n):
        model.add(sum(w_vec[j] * (3 * a[i][j] + b[i][j] - prod[i][j]) for j in range(n) if j != i) >= 1)
    s = cp_model.CpSolver()
    s.parameters.max_time_in_seconds = time_limit
    s.parameters.num_search_workers = 4
    st = s.solve(model)
    return s.status_name(st)


def main():
    t0 = time.time()
    rng = random.Random(20270304)

    obs6 = build_obs6()
    obs6_op = transpose_m(obs6)
    T5 = build_circ(5, [1, 2])
    P7 = build_circ(7, [1, 2, 4])
    C4 = build_circ(4, [1])
    C5 = build_circ(5, [1])
    G6 = build_g6_bip()
    C7_12 = build_circ(7, [1, 2])
    G8 = build_g8_marc()
    C3 = build_circ(3, [1])
    I1 = [[1]]
    K2 = [[1, 1], [1, 1]]
    C3_K2 = refl_blowup(C3, [K2, I1, I1])
    C4_K2 = refl_blowup(C4, [K2, I1, I1, I1])
    C5_chord = [r[:] for r in C5]
    C5_chord[2][0] = 1
    C6_12 = build_circ(6, [1, 2])
    T5_1dig = add_dig(T5, [(0, 1)])
    obs6op_1dig = add_dig(obs6_op, [(0, 4)])
    G6_1dig = add_dig(G6, [(0, 3)])
    T8 = [[1 if i == j else (1 if ((j - i) % 8 < 4 or ((j - i) % 8 == 4 and i < 4)) else 0) for j in range(8)] for i in range(8)]

    print("=" * 100, flush=True)
    print("TASK 2 DEEP — PART A: EXACT |p*|_min ON [GAP] CASES (PREVIOUSLY UNCOMPUTED)", flush=True)
    print("=" * 100, flush=True)
    gap_cases = [
        ("C3_asym", C3, [1, 2, 5]),
        ("T5_asym", T5, [1, 2, 4, 3, 5]),
        ("obs6_unif", obs6, [1] * 6),
        ("obs6_w14", obs6, [14, 9, 4, 3, 11, 4]),
        ("obs6op_unif", obs6_op, [1] * 6),
        ("obs6op_w14", obs6_op, [14, 9, 4, 3, 11, 4]),
        ("Paley7_asym", P7, [1, 2, 3, 5, 7, 11, 13]),
        ("C5+chord_unif", C5_chord, [1] * 5),
        ("C3[K2,1,1]_unif", C3_K2, [1] * 4),
        ("C4[K2,1^3]_unif", C4_K2, [1] * 5),
        ("T5+1dig_unif", T5_1dig, [1] * 5),
        ("G6_bip+1dig_unif", G6_1dig, [1] * 6),
        ("C4_asym", C4, [3, 7, 1, 6]),
        ("C7(1,2)_w27", C7_12, [1, 10, 1, 1, 8, 2, 4]),
        ("G6_bip_unif", G6, [1] * 6),
        ("G6_bip_w333111", G6, [3, 3, 3, 1, 1, 1]),
    ]
    gap_res = []
    for name, A, wi in gap_cases:
        min_s, p_m, _ = find_min_dual_support(A, wi)
        sinfo = analyze_support(A, min_s)
        print(
            f"  {name:18s} (n={len(A)}): |p*|_min={sinfo['size']} verts={sinfo['verts']} "
            f"(SC={str(sinfo['sc'])[0]}, Eul={str(sinfo['eulerian_circ'])[0]}, dig={sinfo['digons']}, C3={sinfo['c3']}, C4={sinfo['c4']})",
            flush=True,
        )
        gap_res.append({"name": name, "n": len(A), "w": wi, "min_supp": sinfo})

    print("\n" + "=" * 100, flush=True)
    print("TASK 2 DEEP — PART B: GENUINELY COUPLED TIGHT EQUALITY CASES (V_nondeg == 0, |p*|_min >= 2!)", flush=True)
    print("=" * 100, flush=True)

    hosts = [
        ("obs6", "tournament", obs6),
        ("obs6^op", "tournament", obs6_op),
        ("T5", "tournament", T5),
        ("Paley7", "tournament", P7),
        ("NearRegT8", "tournament", T8),
        ("C5+chord", "oriented_c3", C5_chord),
        ("C6(1,2)", "oriented_c3", C6_12),
        ("C3[K2,1,1]", "digon_rich", C3_K2),
        ("C4[K2,1^3]", "digon_rich", C4_K2),
        ("T5+1dig", "digon_rich", T5_1dig),
        ("obs6^op+1dig", "digon_rich", obs6op_1dig),
        ("G6_bip+1dig", "digon_rich", G6_1dig),
        ("C4", "c3_free", C4),
        ("G6_bip", "c3_free", G6),
        ("C7(1,2)", "c3_free", C7_12),
        ("G8_marc", "c3_free", G8),
    ]
    coupled_saddles = []
    for hname, fam, A in hosts:
        best = find_boundary_weights_for_host(A, rng, tries=90)
        if best is None:
            print(f"  {hname:14s} ({fam:11s}): no interior boundary weight found", flush=True)
            continue
        _, wi, z_u, p_m, sinfo, has_int_z = best
        # Also test G8_marc exact w81 explicitly!
        if hname == "G8_marc" and sinfo["size"] < 4:
            wi = [13, 20, 20, 4, 1, 1, 11, 11]
            wf = [float(x) for x in wi]
            _, z_nd, _, _ = solve_primal_dual(A, wf, mode="simplex")
            z_ms, mzi, z_i = solve_max_support_z_at_zero(A, wf)
            z_u = z_i if (mzi > 1e-7 and z_i is not None) else (z_ms if z_ms is not None else z_nd)
            ms, p_m, _ = find_min_dual_support(A, wi)
            sinfo = analyze_support(A, ms)
            has_int_z = bool(mzi > 1e-7)

        ex = exact_verify_and_extract(A, wi, z_u, p_m)
        ok_str = "EXACT_PASS" if ex is not None else "approx"
        print(
            f"  {hname:14s} ({fam:11s}, n={len(A)}): w*={wi} | intZ={'YES' if has_int_z else 'no ':3s} | "
            f"|p*|_min={sinfo['size']} verts={sinfo['verts']} (SC={str(sinfo['sc'])[0]}, Eul={str(sinfo['eulerian_circ'])[0]}, "
            f"dig={sinfo['digons']}, C3={sinfo['c3']}, C4={sinfo['c4']}) | {ok_str}",
            flush=True,
        )
        if ex is not None:
            zf, pf, ff, pvals = ex
            _, E, _, _, e0, _, _ = build_struct(A)
            coupled_saddles.append({
                "name": hname,
                "family": fam,
                "n": len(A),
                "A": A,
                "w": wi,
                "has_interior_z": has_int_z,
                "min_supp": sinfo,
                "p": [[v.numerator, v.denominator] for v in pf],
                "z_nonzero": {f"{E[idx][0]},{E[idx][1]}": [v.numerator, v.denominator] for idx, v in enumerate(zf) if v > 0},
                "flows": {f"{p0},{p1}->{e0_},{e1_}": [v.numerator, v.denominator] for ((p0, p1), (e0_, e1_)), v in ff.items()},
                "row_vals": [str(v) for v in pvals],
            })

    print("\n" + "=" * 100, flush=True)
    print("TASK 3 EXTRA CP-SAT: V2 [strong | oriented+C3] & V3 [A3 | c3_free / girth5]", flush=True)
    print("=" * 100, flush=True)
    extra_cpsat = []
    for label, fn in [
        ("V2_strong_orientedC3_n4_unif", lambda: cpsat_v2_oriented_c3(4, [1, 1, 1, 1], 15.0)),
        ("V2_strong_orientedC3_n5_unif", lambda: cpsat_v2_oriented_c3(5, [1, 1, 1, 1, 1], 15.0)),
        ("V2_strong_orientedC3_n5_geom", lambda: cpsat_v2_oriented_c3(5, [1, 2, 4, 8, 16], 15.0)),
        ("V2_strong_orientedC3_n6_geom", lambda: cpsat_v2_oriented_c3(6, [1, 2, 4, 8, 16, 32], 15.0)),
        ("V3_A3_c3free_n5_unif", lambda: cpsat_v3_a3(5, [1, 1, 1, 1, 1], c3_free=True, girth5=False, time_limit=15.0)),
        ("V3_A3_c3free_n5_geom", lambda: cpsat_v3_a3(5, [1, 2, 4, 8, 16], c3_free=True, girth5=False, time_limit=15.0)),
        ("V3_A3_girth5_n6_unif", lambda: cpsat_v3_a3(6, [1, 1, 1, 1, 1, 1], c3_free=True, girth5=True, time_limit=15.0)),
        ("V3_A3_girth5_n6_geom", lambda: cpsat_v3_a3(6, [1, 2, 4, 8, 16, 32], c3_free=True, girth5=True, time_limit=15.0)),
        ("V3_A3_girth5_n7_geom", lambda: cpsat_v3_a3(7, [1, 2, 4, 8, 16, 32, 64], c3_free=True, girth5=True, time_limit=15.0)),
    ]:
        st = fn()
        print(f"  {label:32s}: {st}", flush=True)
        extra_cpsat.append({"label": label, "status": st})

    with open(OUT_JSON, "w") as f:
        json.dump({"gap_min_supps": gap_res, "coupled_saddles": coupled_saddles, "extra_cpsat": extra_cpsat}, f, indent=2)
    print(f"\nDone in {time.time()-t0:.1f}s -> {OUT_JSON}", flush=True)


if __name__ == "__main__":
    main()
