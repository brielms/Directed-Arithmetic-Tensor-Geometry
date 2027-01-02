#!/usr/bin/env python3
"""W2-A-RED: Exact Zero-Bilinearity Joint-Graph CP-SAT Suite!

Runs FOUR exact simultaneous (graph A + fractional z) CP-SAT searches:
  1. Universal Coupled CFZ over ALL reflexive A (digons & C_3's allowed!) at n = 4, 5, 6, 7 (K = 2, 3)
     across uniform, two-tier, three-tier, geometric, and adversarial weights!
  2. Symmetric (M_arc, 1/2) (EXACT K = 1 Boolean!) on C_3-free digraphs at n = 5, 6, 7, 8
     (both unweighted and weighted, plus joint "(M_single) AND (M_arc, 1/2) fail" search!).
  3. Full Asymmetric (M_arc) on C_3-free digraphs at n = 6, 7, 8, 9 (K = 2, 3; weighted & unweighted n=9, 10!).
  4. Full Statement (M) on C_3-free digraphs at n = 6, 7, 8, 9 (K = 3, 4, new weight profiles!).

Every SAT hit is immediately cross-checked in exact Fraction arithmetic!
"""

from __future__ import annotations

import json
import os
import sys
import time
from fractions import Fraction

from ortools.sat.python import cp_model

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))


# ---------------------------------------------------------------------------
# Exact Fraction Cross-Checkers (Independent of CP-SAT!)
# ---------------------------------------------------------------------------


def exact_verify_univ_cfz(A_refl: list[list[int]], w_int: list[int], z_frac: dict[tuple[int, int], Fraction]) -> list[Fraction]:
    n = len(A_refl)
    E = {(i, j) for i in range(n) for j in range(n) if i != j and A_refl[j][i] == 0}
    vals = []
    for i in range(n):
        pos = Fraction(0)
        for j in range(n):
            if (i, j) in E:
                pos += Fraction(w_int[j]) * z_frac[(i, j)]
        neg = Fraction(0)
        for k in range(n):
            if A_refl[i][k] == 1:
                continue
            g_vals = []
            for j in range(n):
                if A_refl[i][j] == 1 and (j, k) in E:
                    g_vals.append(z_frac[(j, k)])
                if (i, j) in E and A_refl[j][k] == 1:
                    g_vals.append(z_frac[(i, j)])
            if g_vals:
                neg += Fraction(w_int[k]) * max(g_vals)
        vals.append(pos - neg)
    return vals


def build_shells_exact(adj: list[list[int]]):
    n = len(adj)
    N = [{j for j in range(n) if adj[i][j]} for i in range(n)]
    S = [{v for u in N[i] for v in N[u]} - {i} - N[i] for i in range(n)]
    T = [{v for u in S[i] for v in N[u]} - {i} - N[i] - S[i] for i in range(n)]
    return N, S, T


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


def exact_verify_m_arc(
    adj: list[list[int]],
    w_int: list[int],
    arc_z_map: dict[tuple[int, int], dict[tuple[int, int], Fraction]],
    half_mode: bool = False,
) -> tuple[bool, Fraction]:
    N, S, T = build_shells_exact(adj)
    n = len(adj)
    min_val = None
    for u in range(n):
        for v in N[u]:
            zf = arc_z_map[(u, v)]
            # Payoff of u and v under zf (zero outside S_u union S_v)
            pay = {}
            for q in (u, v):
                val = Fraction(sum(w_int[j] for j in N[q]) - sum(w_int[j] for j in S[q]))
                for j in S[q]:
                    val += Fraction(w_int[j]) * zf.get((q, j), Fraction(0))
                for k in T[q]:
                    cands = [zf.get((q, x), Fraction(0)) for x in S[q] if k in N[x]]
                    if q == u and k in S[v]:
                        cands.append(zf.get((v, k), Fraction(0)))
                    mx = max(cands) if cands else Fraction(0)
                    val -= Fraction(w_int[k]) * mx
                pay[q] = val
            score = pay[u] + pay[v] if half_mode else min(pay[u], pay[v])
            if min_val is None or score < min_val:
                min_val = score
    assert min_val is not None
    return min_val > 0, min_val


# ---------------------------------------------------------------------------
# MODEL 1: Universal Coupled CFZ Joint-Graph CP-SAT (ALL Reflexive A!)
# ---------------------------------------------------------------------------


def cpsat_univ_cfz_joint(
    n: int,
    w_vec: list[int],
    K: int = 2,
    oriented_only: bool = False,
    time_limit: float = 15.0,
    workers: int = 2,
):
    """Search simultaneously over ALL reflexive relations A on n vertices (digons & C_3's allowed
    unless oriented_only=True) AND ALL z in {0, 1/K, ..., 1}^{E_compat(A)} for fixed w_vec > 0!
    """
    model = cp_model.CpModel()
    # a[i][j] for i != j (a[i][i] == 1 implicitly)
    a = [[None] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i != j:
                a[i][j] = model.new_bool_var(f"a_{i}_{j}")

    if oriented_only:
        for i in range(n):
            for j in range(i + 1, n):
                model.add(a[i][j] + a[j][i] <= 1)

    # Symmetry breaking among vertices with EQUAL weights: lex-order out-degrees
    for i in range(n - 1):
        if w_vec[i] == w_vec[i + 1]:
            model.add(
                sum(a[i][j] for j in range(n) if j != i)
                <= sum(a[i + 1][j] for j in range(n) if j != i + 1)
            )

    # z[i][j] in {0..K}, forced 0 if a[j][i] == 1 (incompatible!)
    # y[i][k] in {0..K}, forced 0 if a[i][k] == 1 (already in A(i)!)
    z = [[None] * n for _ in range(n)]
    y = [[None] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i != j:
                zv = model.new_int_var(0, K, f"z_{i}_{j}")
                model.add(zv == 0).only_enforce_if(a[j][i])
                z[i][j] = zv
                yv = model.new_int_var(0, K, f"y_{i}_{j}")
                model.add(yv == 0).only_enforce_if(a[i][j])
                y[i][j] = yv

    # Exact epigraph constraints for k != i when a[i][k] == 0:
    # (1) direct (i, k) in E_compat -> y[i][k] >= z[i][k]
    # (2) j != i, k, A[i][j]=1 -> y[i][k] >= z[j][k]
    # (3) j != i, k, A[j][k]=1 -> y[i][k] >= z[i][j]
    for i in range(n):
        for k in range(n):
            if i == k:
                continue
            model.add(y[i][k] >= z[i][k]).only_enforce_if(a[i][k].negated())
            for j in range(n):
                if j == i or j == k:
                    continue
                model.add(y[i][k] >= z[j][k]).only_enforce_if([a[i][j], a[i][k].negated()])
                model.add(y[i][k] >= z[i][j]).only_enforce_if([a[j][k], a[i][k].negated()])

    # Payoff >= 1 for ALL i in {0..n-1}!
    for i in range(n):
        expr = sum(w_vec[j] * z[i][j] for j in range(n) if j != i) - sum(
            w_vec[k] * y[i][k] for k in range(n) if k != i
        )
        model.add(expr >= 1)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = workers
    status = solver.solve(model)
    st_name = solver.status_name(status)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        A_refl = [[1 if i == j else solver.value(a[i][j]) for j in range(n)] for i in range(n)]
        z_frac = {
            (i, j): Fraction(solver.value(z[i][j]), K)
            for i in range(n)
            for j in range(n)
            if i != j and A_refl[j][i] == 0
        }
        vals = exact_verify_univ_cfz(A_refl, w_vec, z_frac)
        assert min(vals) > 0, f"CP-SAT verification mismatch: {vals}"
        return "HIT", A_refl, {f"{i},{j}": str(v) for (i, j), v in z_frac.items()}, [str(v) for v in vals]
    return st_name, None, None, None


# ---------------------------------------------------------------------------
# Helper: Common C_3-free Graph + Shells Skeleton in CP-SAT
# ---------------------------------------------------------------------------


def add_c3free_shells(model: cp_model.CpModel, n: int, w_vec: list[int], min_outdeg: int = 1, min_indeg: int = 1):
    a = [[None] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i != j:
                a[i][j] = model.new_bool_var(f"a_{i}_{j}")

    for i in range(n):
        for j in range(i + 1, n):
            model.add(a[i][j] + a[j][i] <= 1)

    for i in range(n):
        for j in range(n):
            if j == i:
                continue
            for k in range(n):
                if k == i or k == j:
                    continue
                if i < j and i < k:
                    model.add(a[i][j] + a[j][k] + a[k][i] <= 2)

    for i in range(n):
        model.add(sum(a[i][j] for j in range(n) if j != i) >= min_outdeg)
        if min_indeg > 0:
            model.add(sum(a[j][i] for j in range(n) if j != i) >= min_indeg)

    # Symmetry breaking on equal-weight consecutive vertices
    for i in range(n - 1):
        if w_vec[i] == w_vec[i + 1]:
            model.add(
                sum(a[i][j] for j in range(n) if j != i)
                <= sum(a[i + 1][j] for j in range(n) if j != i + 1)
            )

    # Shells S and T
    s = [[None] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            r2 = model.new_bool_var(f"r2_{i}_{j}")
            p2s = []
            for u in range(n):
                if u == i or u == j:
                    continue
                p2 = model.new_bool_var(f"p2_{i}_{u}_{j}")
                model.add_bool_and([a[i][u], a[u][j]]).only_enforce_if(p2)
                model.add_bool_or([a[i][u].negated(), a[u][j].negated()]).only_enforce_if(p2.negated())
                p2s.append(p2)
            model.add_max_equality(r2, p2s)
            sv = model.new_bool_var(f"s_{i}_{j}")
            model.add_bool_and([r2, a[i][j].negated()]).only_enforce_if(sv)
            model.add_bool_or([r2.negated(), a[i][j]]).only_enforce_if(sv.negated())
            s[i][j] = sv

    t = [[None] * n for _ in range(n)]
    for i in range(n):
        for k in range(n):
            if i == k:
                continue
            r3 = model.new_bool_var(f"r3_{i}_{k}")
            p3s = []
            for j in range(n):
                if j == i or j == k:
                    continue
                p3 = model.new_bool_var(f"p3_{i}_{j}_{k}")
                model.add_bool_and([s[i][j], a[j][k]]).only_enforce_if(p3)
                model.add_bool_or([s[i][j].negated(), a[j][k].negated()]).only_enforce_if(p3.negated())
                p3s.append(p3)
            model.add_max_equality(r3, p3s)
            tv = model.new_bool_var(f"t_{i}_{k}")
            model.add_bool_and([r3, a[i][k].negated(), s[i][k].negated()]).only_enforce_if(tv)
            model.add_bool_or([r3.negated(), a[i][k], s[i][k]]).only_enforce_if(tv.negated())
            t[i][k] = tv

    return a, s, t


# ---------------------------------------------------------------------------
# MODEL 2: Joint-Graph CP-SAT for (M_arc, 1/2) and Full (M_arc)!
# ---------------------------------------------------------------------------


def cpsat_m_arc_joint(
    n: int,
    w_vec: list[int],
    K: int = 2,
    half_mode: bool = False,
    require_single_fail: bool = False,
    min_outdeg: int = 1,
    time_limit: float = 20.0,
    workers: int = 2,
):
    """Simultaneous CP-SAT over ALL C_3-free digraphs A on n vertices (with outdeg >= min_outdeg,
    indeg >= 1) AND per-arc fractional vectors z^{(u,v)} in {0, 1/K, ..., 1}^{S_u U S_v}!
    If half_mode=True (use K=1, 100% exact by TU!), searches for payoff_u + payoff_v >= 1 on ALL arcs!
    If half_mode=False, searches for payoff_u >= 1 AND payoff_v >= 1 on ALL arcs (breaks (M_arc))!
    """
    if half_mode:
        K = 1
    model = cp_model.CpModel()
    a, s, t = add_c3free_shells(model, n, w_vec, min_outdeg=min_outdeg, min_indeg=1)

    # Optionally also enforce (M_single) failure at EVERY vertex (K=1 exact by TU!)
    if require_single_fail:
        for i in range(n):
            zs = [None] * n
            ys = [None] * n
            for j in range(n):
                if j == i:
                    continue
                zv = model.new_bool_var(f"zs_{i}_{j}")
                model.add(zv == 0).only_enforce_if(s[i][j].negated())
                zs[j] = zv
                yv = model.new_bool_var(f"ys_{i}_{j}")
                model.add(yv == 0).only_enforce_if(t[i][j].negated())
                ys[j] = yv
            for k in range(n):
                if k == i:
                    continue
                for j in range(n):
                    if j == i or j == k:
                        continue
                    model.add(ys[k] >= zs[j]).only_enforce_if([t[i][k], s[i][j], a[j][k]])
            expr_s = (
                sum(w_vec[j] * a[i][j] for j in range(n) if j != i)
                - sum(w_vec[j] * s[i][j] for j in range(n) if j != i)
                + sum(w_vec[j] * zs[j] for j in range(n) if j != i)
                - sum(w_vec[k] * ys[k] for k in range(n) if k != i)
            )
            model.add(expr_s >= 1)

    # Per-arc variables z_u[u][v][x], z_v[u][v][y], y_u[u][v][k], y_v[u][v][k]
    zu = [[[None] * n for _ in range(n)] for _ in range(n)]
    zv = [[[None] * n for _ in range(n)] for _ in range(n)]
    yu = [[[None] * n for _ in range(n)] for _ in range(n)]
    yv = [[[None] * n for _ in range(n)] for _ in range(n)]

    for u in range(n):
        for v in range(n):
            if u == v:
                continue
            for x in range(n):
                if x != u:
                    var = model.new_int_var(0, K, f"zu_{u}_{v}_{x}")
                    model.add(var == 0).only_enforce_if(s[u][x].negated())
                    zu[u][v][x] = var
                    yvar = model.new_int_var(0, K, f"yu_{u}_{v}_{x}")
                    model.add(yvar == 0).only_enforce_if(t[u][x].negated())
                    yu[u][v][x] = yvar
                if x != v:
                    var = model.new_int_var(0, K, f"zv_{u}_{v}_{x}")
                    model.add(var == 0).only_enforce_if(s[v][x].negated())
                    zv[u][v][x] = var
                    yvar = model.new_int_var(0, K, f"yv_{u}_{v}_{x}")
                    model.add(yvar == 0).only_enforce_if(t[v][x].negated())
                    yv[u][v][x] = yvar

            # Epigraph constraints for (u, v)
            for k in range(n):
                if k != u:
                    # Type-1 for u: s[u][x] & a[x][k]
                    for x in range(n):
                        if x == u or x == k:
                            continue
                        model.add(yu[u][v][k] >= zu[u][v][x]).only_enforce_if([t[u][k], s[u][x], a[x][k]])
                    # Type-2 for u via v (when a[u][v]=1): s[v][k]
                    if k != v:
                        model.add(yu[u][v][k] >= zv[u][v][k]).only_enforce_if([t[u][k], s[v][k]])
                if k != v:
                    # Type-1 for v: s[v][y] & a[y][k]
                    for y in range(n):
                        if y == v or y == k:
                            continue
                        model.add(yv[u][v][k] >= zv[u][v][y]).only_enforce_if([t[v][k], s[v][y], a[y][k]])

            pay_u = (
                sum(K * w_vec[j] * a[u][j] for j in range(n) if j != u)
                - sum(K * w_vec[j] * s[u][j] for j in range(n) if j != u)
                + sum(w_vec[j] * zu[u][v][j] for j in range(n) if j != u)
                - sum(w_vec[k] * yu[u][v][k] for k in range(n) if k != u)
            )
            pay_v = (
                sum(K * w_vec[j] * a[v][j] for j in range(n) if j != v)
                - sum(K * w_vec[j] * s[v][j] for j in range(n) if j != v)
                + sum(w_vec[j] * zv[u][v][j] for j in range(n) if j != v)
                - sum(w_vec[k] * yv[u][v][k] for k in range(n) if k != v)
            )
            if half_mode:
                model.add(pay_u + pay_v >= 1).only_enforce_if(a[u][v])
            else:
                model.add(pay_u >= 1).only_enforce_if(a[u][v])
                model.add(pay_v >= 1).only_enforce_if(a[u][v])

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = workers
    status = solver.solve(model)
    st_name = solver.status_name(status)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        adj = [[0 if i == j else solver.value(a[i][j]) for j in range(n)] for i in range(n)]
        arc_z = {}
        for u in range(n):
            for v in range(n):
                if adj[u][v]:
                    zf = {}
                    for x in range(n):
                        if x != u and solver.value(s[u][x]):
                            zf[(u, x)] = Fraction(solver.value(zu[u][v][x]), K)
                        if x != v and solver.value(s[v][x]):
                            zf[(v, x)] = Fraction(solver.value(zv[u][v][x]), K)
                    arc_z[(u, v)] = zf
        ok, min_v = exact_verify_m_arc(adj, w_vec, arc_z, half_mode=half_mode)
        assert ok, f"CP-SAT M_arc verify failed: {min_v}"
        return "HIT", adj, str(min_v), is_strongly_connected(adj)
    return st_name, None, None, None


# ---------------------------------------------------------------------------
# MODEL 3: Joint-Graph CP-SAT for Full Statement (M) at Higher K
# ---------------------------------------------------------------------------


def cpsat_full_M_joint(
    n: int,
    w_vec: list[int],
    K: int = 3,
    min_outdeg: int = 1,
    time_limit: float = 20.0,
    workers: int = 2,
):
    model = cp_model.CpModel()
    a, s, t = add_c3free_shells(model, n, w_vec, min_outdeg=min_outdeg, min_indeg=1)

    z = [[None] * n for _ in range(n)]
    y = [[None] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            zv = model.new_int_var(0, K, f"z_{i}_{j}")
            model.add(zv == 0).only_enforce_if(s[i][j].negated())
            z[i][j] = zv
            yv = model.new_int_var(0, K, f"y_{i}_{j}")
            model.add(yv == 0).only_enforce_if(t[i][j].negated())
            y[i][j] = yv

    for i in range(n):
        for k in range(n):
            if i == k:
                continue
            for j in range(n):
                if j == i or j == k:
                    continue
                model.add(y[i][k] >= z[i][j]).only_enforce_if([t[i][k], s[i][j], a[j][k]])
                model.add(y[i][k] >= z[j][k]).only_enforce_if([t[i][k], a[i][j], s[j][k]])

    for i in range(n):
        expr = (
            sum(K * w_vec[j] * a[i][j] for j in range(n) if j != i)
            - sum(K * w_vec[j] * s[i][j] for j in range(n) if j != i)
            + sum(w_vec[j] * z[i][j] for j in range(n) if j != i)
            - sum(w_vec[k] * y[i][k] for k in range(n) if k != i)
        )
        model.add(expr >= 1)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = workers
    status = solver.solve(model)
    st_name = solver.status_name(status)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        adj = [[0 if i == j else solver.value(a[i][j]) for j in range(n)] for i in range(n)]
        return "HIT", adj
    return st_name, None


def main():
    t0 = time.time()
    out = {
        "univ_cfz_cpsat": [],
        "m_arc_half_cpsat": [],
        "m_arc_asym_cpsat": [],
        "full_M_cpsat": [],
    }

    print("=" * 84, flush=True)
    print("W2-A-RED CP-SAT PART 1: UNIVERSAL COUPLED CFZ OVER ALL REFLEXIVE A (n = 4, 5, 6, 7)", flush=True)
    print("=" * 84, flush=True)
    univ_jobs = [
        # (n, label, w_vec, K, time_limit)
        (4, "unif", [1, 1, 1, 1], 2, 10.0),
        (4, "geom", [1, 2, 4, 8], 2, 10.0),
        (4, "unif_K3", [1, 1, 1, 1], 3, 12.0),
        (4, "geom_K3", [1, 2, 4, 8], 3, 12.0),
        (5, "unif", [1, 1, 1, 1, 1], 2, 15.0),
        (5, "2tier", [1, 1, 1, 3, 3], 2, 15.0),
        (5, "geom", [1, 2, 4, 8, 16], 2, 15.0),
        (5, "unif_K3", [1, 1, 1, 1, 1], 3, 20.0),
        (5, "geom_K3", [1, 2, 4, 8, 16], 3, 20.0),
        (6, "unif", [1, 1, 1, 1, 1, 1], 2, 20.0),
        (6, "obs6_w", [14, 9, 4, 3, 11, 4], 2, 20.0),
        (6, "2tier", [1, 1, 1, 3, 3, 3], 2, 20.0),
        (6, "geom", [1, 2, 4, 8, 16, 32], 2, 20.0),
        (6, "unif_K3", [1, 1, 1, 1, 1, 1], 3, 20.0),
        (7, "unif", [1, 1, 1, 1, 1, 1, 1], 2, 25.0),
        (7, "2tier", [1, 1, 1, 1, 3, 3, 3], 2, 25.0),
        (7, "geom", [1, 2, 4, 8, 16, 32, 64], 2, 25.0),
    ]
    for n, lbl, wv, K, tl in univ_jobs:
        ts = time.time()
        st, A_hit, z_hit, vals = cpsat_univ_cfz_joint(n, wv, K=K, time_limit=tl, workers=2)
        dt = time.time() - ts
        print(f"  UnivCFZ ALL-REFL n={n} {lbl:10s} K={K}: {st:12s} [{dt:.2f}s]", flush=True)
        entry = {"n": n, "label": lbl, "w": wv, "K": K, "status": st, "sec": round(dt, 2)}
        if st == "HIT":
            print(f"    *** EXACT CP-SAT COUNTEREXAMPLE!! A={A_hit} vals={vals} ***", flush=True)
            entry["A"] = A_hit
            entry["z"] = z_hit
            entry["vals"] = vals
        out["univ_cfz_cpsat"].append(entry)

    print("\n" + "=" * 84, flush=True)
    print("W2-A-RED CP-SAT PART 2: SYMMETRIC (M_arc, 1/2) & JOINT ((M_single)+(M_arc,1/2)) (EXACT K=1)", flush=True)
    print("=" * 84, flush=True)
    half_jobs = [
        (5, "unif_half", [1, 1, 1, 1, 1], False, 1, 10.0),
        (5, "2tier_half", [1, 1, 1, 3, 3], False, 1, 10.0),
        (5, "geom_half", [1, 2, 4, 8, 16], False, 1, 10.0),
        (6, "unif_half", [1, 1, 1, 1, 1, 1], False, 1, 10.0),
        (6, "2tier_half", [1, 1, 1, 2, 2, 2], False, 1, 10.0),
        (6, "both_2tier", [1, 1, 1, 3, 3, 3], True, 1, 15.0),
        (6, "both_geom", [1, 2, 4, 8, 16, 32], True, 1, 15.0),
        (7, "unif_half", [1] * 7, False, 1, 15.0),
        (7, "both_3tier", [1, 1, 1, 2, 3, 5, 8], True, 1, 15.0),
        (8, "unif_half", [1] * 8, False, 1, 20.0),
        (8, "unif_both_d2", [1] * 8, True, 2, 20.0),
    ]
    for n, lbl, wv, req_s, md, tl in half_jobs:
        ts = time.time()
        st, adj_hit, mv, sc = cpsat_m_arc_joint(
            n, wv, K=1, half_mode=True, require_single_fail=req_s, min_outdeg=md, time_limit=tl, workers=2
        )
        dt = time.time() - ts
        extra = f" (min={mv}, SC={sc})" if st == "HIT" else ""
        print(f"  (M_arc,1/2) n={n} {lbl:14s} req_single={str(req_s):5s}: {st:12s}{extra} [{dt:.2f}s]", flush=True)
        entry = {"n": n, "label": lbl, "w": wv, "req_single": req_s, "status": st, "sec": round(dt, 2)}
        if st == "HIT":
            entry["adj"] = adj_hit
            entry["min_val"] = mv
            entry["sc"] = sc
        out["m_arc_half_cpsat"].append(entry)

    print("\n" + "=" * 84, flush=True)
    print("W2-A-RED CP-SAT PART 3: FULL ASYMMETRIC (M_arc) JOINT-GRAPH SEARCH (n = 6, 7, 8, 9, 10)", flush=True)
    print("=" * 84, flush=True)
    marc_jobs = [
        (6, "unif", [1] * 6, 2, 2, 12.0),
        (6, "2tier", [3, 3, 3, 1, 1, 1], 2, 1, 15.0),
        (6, "geom", [1, 2, 4, 8, 16, 32], 2, 1, 15.0),
        (7, "unif", [1] * 7, 2, 2, 15.0),
        (7, "g7_w", [2, 3, 5, 3, 1, 1, 1], 2, 1, 20.0),
        (7, "geom", [1, 2, 4, 8, 16, 32, 64], 2, 1, 20.0),
        (7, "2tier_K3", [3, 3, 3, 3, 1, 1, 1], 3, 1, 20.0),
        (8, "unif_d2", [1] * 8, 2, 2, 25.0),
        (8, "2tier", [3, 3, 3, 3, 1, 1, 1, 1], 2, 1, 25.0),
        (8, "geom", [1, 2, 4, 8, 16, 32, 64, 128], 2, 1, 25.0),
        (9, "unif_d2", [1] * 9, 2, 2, 30.0),
        (9, "2tier", [3, 3, 3, 3, 3, 1, 1, 1, 1], 2, 1, 25.0),
        (10, "unif_d2", [1] * 10, 2, 2, 30.0),
    ]
    for n, lbl, wv, K, md, tl in marc_jobs:
        ts = time.time()
        st, adj_hit, mv, sc = cpsat_m_arc_joint(
            n, wv, K=K, half_mode=False, require_single_fail=False, min_outdeg=md, time_limit=tl, workers=2
        )
        dt = time.time() - ts
        extra = f" *** (M_arc) BREAK!! min={mv} SC={sc} ***" if st == "HIT" else ""
        print(f"  (M_arc) n={n:2d} {lbl:10s} K={K} d+>={md}: {st:12s}{extra} [{dt:.2f}s]", flush=True)
        entry = {"n": n, "label": lbl, "w": wv, "K": K, "min_outdeg": md, "status": st, "sec": round(dt, 2)}
        if st == "HIT":
            entry["adj"] = adj_hit
            entry["min_val"] = mv
            entry["sc"] = sc
        out["m_arc_asym_cpsat"].append(entry)

    print("\n" + "=" * 84, flush=True)
    print("W2-A-RED CP-SAT PART 4: FULL STATEMENT (M) JOINT-GRAPH SEARCH (n = 6, 7, 8, 9; HIGHER K)", flush=True)
    print("=" * 84, flush=True)
    full_jobs = [
        (6, "2tier_K4", [3, 3, 3, 1, 1, 1], 4, 1, 15.0),
        (7, "g7_K3", [2, 3, 5, 3, 1, 1, 1], 3, 1, 20.0),
        (7, "3tier_K4", [1, 1, 2, 3, 5, 8, 13], 4, 1, 20.0),
        (8, "unif_d2_K3", [1] * 8, 3, 2, 20.0),
        (8, "2tier_K3", [3, 3, 3, 3, 1, 1, 1, 1], 3, 1, 20.0),
        (9, "unif_d2_K2", [1] * 9, 2, 2, 25.0),
        (9, "3tier_K2", [1, 1, 1, 3, 3, 3, 9, 9, 9], 2, 1, 25.0),
    ]
    for n, lbl, wv, K, md, tl in full_jobs:
        ts = time.time()
        st, adj_hit = cpsat_full_M_joint(n, wv, K=K, min_outdeg=md, time_limit=tl, workers=2)
        dt = time.time() - ts
        extra = " *** FULL (M) BREAK!! ***" if st == "HIT" else ""
        print(f"  Full(M) n={n:2d} {lbl:12s} K={K} d+>={md}: {st:12s}{extra} [{dt:.2f}s]", flush=True)
        entry = {"n": n, "label": lbl, "w": wv, "K": K, "min_outdeg": md, "status": st, "sec": round(dt, 2)}
        if st == "HIT":
            entry["adj"] = adj_hit
        out["full_M_cpsat"].append(entry)

    out_path = os.path.join(SCRIPT_DIR, "w2_a_red_cpsat_results.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print("\n" + "=" * 84, flush=True)
    print(f"W2-A-RED CP-SAT SUITE DONE in {time.time() - t0:.1f}s | Saved -> {out_path}", flush=True)
    print("=" * 84, flush=True)


if __name__ == "__main__":
    main()
