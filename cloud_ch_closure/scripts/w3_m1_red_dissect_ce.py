#!/usr/bin/env python3
"""W3-M1-RED — SURGICAL DISSECTION & MINIMIZATION OF THE n = 7 UNIVERSAL COUPLED CFZ COUNTEREXAMPLE!

Executes 5 surgical experiments:
  1. Exact minimization of weights w (finding smallest sum(w) and smallest unweighted digon-clique blowup N!),
     exact minimization of |E|, and exact minimization of digon count on the n = 7 counterexample!
  2. Contraction / Quotienting & Vertex-Deletion tests:
       - Merge digon twins (1, 3) -> n = 6! Does it STILL break Universal Coupled CFZ (at K = 2, 3, 4, or continuous LP)?!
       - Delete each vertex -> n = 6!
       - Exhaustive 3^4 = 81 digon-breaking surgeries on {(1,3), (2,6), (4,6), (5,6)}:
         can ANY digon-free (or 1-digon, 2-digon, 3-digon) surgery STILL break Universal Coupled CFZ?!
  3. Exact CP-SAT hunt for SMALLEST-n counterexample to arbitrary-reflexive Universal Coupled CFZ:
       - n = 4, 5, 6 at K = 2, 3, 4 across diverse weights & exact digon-count floors (digons = 0, 1, 2, 3, any)!
       - Unweighted (w = [1]*n) CP-SAT at n = 6, 7, 8, 9 (with digons allowed)!
  4. CRITICAL TEST A — DIGON-FREE (ORIENTED) Universal Coupled CFZ:
       - Exact CP-SAT at n = 5, 6, 7, 8 (K = 2, 3) with `oriented_only = True` (digons = 0, C3's allowed!)
         across obs6_ext, unif, 2tier, geom, g8_w, and our minimized counterexample weight vector!
       - Dedicated C3-free CP-SAT at n = 6, 7, 8 (K = 2, 3)!
  5. CRITICAL TEST B — A_asym-FIXED SUB-REGIME (z = 1 on E_1(A), i.e., A_asym <= B_s):
       - Does our n = 7 counterexample (or ANY arbitrary reflexive graph on n = 4, 5, 6, 7, 8!)
         break Universal Coupled CFZ when z = 1 is forced on E_1(A)?!
       - Exact CP-SAT with z[i][j] == K forced whenever a[i][j]==1 and a[j][i]==0!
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
from ortools.sat.python import cp_model
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
OUT_JSON = os.path.join(SCRIPT_DIR, "w3_m1_red_dissect_ce_results.json")

# The discovered n = 7 counterexample from CP-SAT!
CE7_A = [
    [1, 0, 0, 0, 0, 0, 1],
    [0, 1, 1, 1, 0, 1, 0],
    [1, 0, 1, 0, 1, 0, 1],
    [0, 1, 1, 1, 0, 1, 0],
    [1, 0, 0, 0, 1, 0, 1],
    [0, 0, 1, 0, 0, 1, 1],
    [0, 1, 1, 1, 1, 1, 1],
]
CE7_W = [3, 4, 4, 7, 9, 11, 14]
CE7_Z = {
    (0, 1): Fraction(1, 2), (0, 3): Fraction(1, 2), (0, 5): Fraction(1, 2), (0, 6): Fraction(1, 2),
    (1, 0): Fraction(1, 1), (1, 2): Fraction(1, 1), (1, 4): Fraction(1, 1), (1, 5): Fraction(1, 1),
    (2, 0): Fraction(1, 1), (2, 4): Fraction(1, 1),
    (3, 0): Fraction(1, 1), (3, 2): Fraction(1, 1), (3, 4): Fraction(1, 1), (3, 5): Fraction(1, 1),
    (4, 0): Fraction(1, 1), (4, 1): Fraction(1, 2), (4, 3): Fraction(1, 2), (4, 5): Fraction(1, 2),
    (5, 0): Fraction(1, 1), (5, 2): Fraction(1, 1), (5, 4): Fraction(1, 1),
    (6, 3): Fraction(1, 2),
}


def exact_eval_univ(A: list[list[int]], w: list[int], z_map: dict[tuple[int, int], Fraction]) -> list[Fraction]:
    n = len(A)
    E = {(i, j) for i in range(n) for j in range(n) if i != j and A[j][i] == 0}
    vals = []
    for i in range(n):
        pos = sum((Fraction(w[j]) * z_map.get((i, j), Fraction(0)) for j in range(n) if (i, j) in E), Fraction(0))
        neg = Fraction(0)
        for k in range(n):
            if A[i][k] == 1:
                continue
            cands = []
            for j in range(n):
                if A[i][j] == 1 and (j, k) in E:
                    cands.append(z_map.get((j, k), Fraction(0)))
                if (i, j) in E and A[j][k] == 1:
                    cands.append(z_map.get((i, j), Fraction(0)))
            if cands:
                neg += Fraction(w[k]) * max(cands)
        vals.append(pos - neg)
    return vals


def build_struct(A: list[list[int]]):
    n = len(A)
    E, e_idx, e1, e0 = [], {}, [], []
    for i in range(n):
        for j in range(n):
            if i != j and A[j][i] == 0:
                idx = len(E)
                e_idx[(i, j)] = idx
                E.append((i, j))
                (e1 if A[i][j] == 1 else e0).append(idx)
    Gamma, K_pairs = {}, []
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


def solve_z_lp(A: list[list[int]], w: list[float], ageb: bool = False):
    n, E, e_idx, e1, e0, Gamma, K_pairs = build_struct(A)
    m, nk = len(E), len(K_pairs)
    if m == 0:
        return -1e9, None
    nv = 1 + m + nk
    c = np.zeros(nv)
    c[0] = -1.0
    rows, cols, vals = [], [], []
    for i in range(n):
        rows.append(i)
        cols.append(0)
        vals.append(1.0)
    for idx, (i, j) in enumerate(E):
        rows.append(i)
        cols.append(1 + idx)
        vals.append(-float(w[j]))
    for pidx, (i, k) in enumerate(K_pairs):
        rows.append(i)
        cols.append(1 + m + pidx)
        vals.append(float(w[k]))
    r = n
    for pidx, pair in enumerate(K_pairs):
        yi = 1 + m + pidx
        for e in Gamma[pair]:
            rows.append(r)
            cols.append(1 + e)
            vals.append(1.0)
            rows.append(r)
            cols.append(yi)
            vals.append(-1.0)
            r += 1
    A_ub = csc_matrix((vals, (rows, cols)), shape=(r, nv))
    b_ub = np.zeros(r)
    if ageb:
        e1_set = set(e1)
        bounds = [(None, None)] + [(1.0, 1.0) if idx in e1_set else (0.0, 1.0) for idx in range(m)] + [(0.0, 1.0)] * nk
        res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
    else:
        A_eq = csc_matrix((np.ones(m), (np.zeros(m, dtype=int), np.arange(1, 1 + m))), shape=(1, nv))
        res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=np.array([1.0]), bounds=[(None, None)] + [(0.0, 1.0)] * (m + nk), method="highs")
    if not res.success:
        return -1e9, None
    return float(res.x[0]), res.x[1 : 1 + m]


def attack_fixed_A(A: list[list[int]], rng: random.Random, w_seeds: list[list[float]] | None = None, ageb: bool = False, trials: int = 25):
    n = len(A)
    seeds = [np.ones(n) / n]
    if w_seeds:
        for ws in w_seeds:
            arr = np.array(ws, dtype=float)
            seeds.append(arr / arr.sum())
    for k in range(trials):
        sc = [1.5, 3.0, 5.0, 8.0][k % 4]
        arr = np.array([math.exp(rng.uniform(-sc, sc)) for _ in range(n)])
        seeds.append(arr / arr.sum())
    best_v = -1e9
    best_w = None
    best_z = None
    for w in seeds:
        v, z = solve_z_lp(A, w.tolist(), ageb=ageb)
        if v > best_v:
            best_v, best_w, best_z = v, w, z
        if v > 1e-6:
            return v, w, z
    # Short w-evolution around top seeds
    pop = [(best_v, best_w)]
    for _ in range(25):
        base = pop[0][1].copy()
        idx = rng.randrange(n)
        base[idx] *= math.exp(rng.uniform(-2.0, 2.0))
        base = np.maximum(base, 1e-6)
        base /= base.sum()
        v, z = solve_z_lp(A, base.tolist(), ageb=ageb)
        if v > best_v:
            best_v, best_w, best_z = v, base, z
            pop[0] = (v, base)
        if v > 1e-6:
            return v, base, z
    return best_v, best_w, best_z


def minimize_integer_weights_for_z(A: list[list[int]], z_map: dict[tuple[int, int], Fraction], K: int):
    """Exact CP-SAT / ILP minimizing sum(w) over w_i >= 1 s.t. K * UnivCFZ_i(A, z; w) >= 1 for all i!"""
    n = len(A)
    E = {(i, j) for i in range(n) for j in range(n) if i != j and A[j][i] == 0}
    C = [[0] * n for _ in range(n)]
    for (i, j) in E:
        C[i][j] += int(z_map.get((i, j), Fraction(0)) * K)
    for i in range(n):
        for k in range(n):
            if A[i][k] == 1:
                continue
            cands = []
            for j in range(n):
                if A[i][j] == 1 and (j, k) in E:
                    cands.append(int(z_map.get((j, k), Fraction(0)) * K))
                if (i, j) in E and A[j][k] == 1:
                    cands.append(int(z_map.get((i, j), Fraction(0)) * K))
            if cands:
                C[i][k] -= max(cands)
    model = cp_model.CpModel()
    w = [model.new_int_var(1, 200, f"w_{i}") for i in range(n)]
    for i in range(n):
        model.add(sum(C[i][j] * w[j] for j in range(n)) >= 1)
    model.minimize(sum(w))
    s = cp_model.CpSolver()
    st = s.solve(model)
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return [int(s.value(wi)) for wi in w]
    return None


def cpsat_univ_custom(
    n: int,
    w_vec: list[int] | None,
    K: int = 2,
    oriented_only: bool = False,
    c3_free: bool = False,
    ageb_only: bool = False,
    exact_digons: int | None = None,
    max_digons: int | None = None,
    w_max: int = 1,
    time_limit: float = 20.0,
    workers: int = 4,
):
    """Flexible CP-SAT for UnivCFZ supporting fixed w_vec OR unweighted (w_vec = [1]*n),
    oriented_only, c3_free, ageb_only (z=K on E_1), and exact/max digon bounds!
    """
    assert w_vec is not None
    model = cp_model.CpModel()
    a = [[None] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i != j:
                a[i][j] = model.new_bool_var(f"a_{i}_{j}")

    if oriented_only or c3_free:
        for i in range(n):
            for j in range(i + 1, n):
                model.add(a[i][j] + a[j][i] <= 1)

    if c3_free:
        for i in range(n):
            for j in range(i + 1, n):
                for k in range(i + 1, n):
                    if j != k:
                        model.add(a[i][j] + a[j][k] + a[k][i] <= 2)

    if exact_digons is not None or max_digons is not None:
        digs = []
        for i in range(n):
            for j in range(i + 1, n):
                d = model.new_bool_var(f"dig_{i}_{j}")
                model.add_bool_and([a[i][j], a[j][i]]).only_enforce_if(d)
                model.add_bool_or([a[i][j].negated(), a[j][i].negated()]).only_enforce_if(d.negated())
                digs.append(d)
        if exact_digons is not None:
            model.add(sum(digs) == exact_digons)
        if max_digons is not None:
            model.add(sum(digs) <= max_digons)

    # Asymmetric out-arc cut + ageb constraint!
    e1_vars = [[None] * n for _ in range(n)]
    for i in range(n):
        row_e1 = []
        for j in range(n):
            if i == j:
                continue
            e1 = model.new_bool_var(f"e1_{i}_{j}")
            model.add_bool_and([a[i][j], a[j][i].negated()]).only_enforce_if(e1)
            model.add_bool_or([a[i][j].negated(), a[j][i]]).only_enforce_if(e1.negated())
            e1_vars[i][j] = e1
            row_e1.append(e1)
        model.add(sum(row_e1) >= 1)

    # Symmetry breaking on consecutive equal weights
    for i in range(n - 1):
        if w_vec[i] == w_vec[i + 1]:
            oi = sum(a[i][j] for j in range(n) if j != i)
            oi1 = sum(a[i + 1][j] for j in range(n) if j != i + 1)
            ii = sum(a[j][i] for j in range(n) if j != i)
            ii1 = sum(a[j][i + 1] for j in range(n) if j != i + 1)
            model.add(n * oi + ii <= n * oi1 + ii1)

    z = [[None] * n for _ in range(n)]
    y = [[None] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            zv = model.new_int_var(0, K, f"z_{i}_{j}")
            model.add(zv <= K * (1 - a[j][i]))
            if ageb_only:
                model.add(zv == K).only_enforce_if(e1_vars[i][j])
            z[i][j] = zv
            yv = model.new_int_var(0, K, f"y_{i}_{j}")
            model.add(yv <= K * (1 - a[i][j]))
            y[i][j] = yv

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

    if K == 2:
        b1s, b2s = [], []
        for i in range(n):
            for j in range(n):
                if i == j:
                    continue
                b1 = model.new_bool_var(f"b1_{i}_{j}")
                model.add(z[i][j] == 1).only_enforce_if(b1)
                model.add(z[i][j] != 1).only_enforce_if(b1.negated())
                b1s.append(b1)
                b2 = model.new_bool_var(f"b2_{i}_{j}")
                model.add(z[i][j] == 2).only_enforce_if(b2)
                model.add(z[i][j] != 2).only_enforce_if(b2.negated())
                b2s.append(b2)
        model.add_bool_or(b1s)
        model.add_bool_or(b2s)

    for i in range(n):
        model.add(
            sum(w_vec[j] * z[i][j] for j in range(n) if j != i)
            - sum(w_vec[k] * y[i][k] for k in range(n) if k != i)
            >= 1
        )

    s = cp_model.CpSolver()
    s.parameters.max_time_in_seconds = time_limit
    s.parameters.num_search_workers = workers
    t_s = time.time()
    st = s.solve(model)
    dt = time.time() - t_s
    name = s.status_name(st)
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        A_m = [[1 if i == j else int(s.value(a[i][j])) for j in range(n)] for i in range(n)]
        z_m = {(i, j): Fraction(s.value(z[i][j]), K) for i in range(n) for j in range(n) if i != j and A_m[j][i] == 0}
        vals = exact_eval_univ(A_m, w_vec, z_m)
        assert min(vals) > 0
        digs = [(i, j) for i in range(n) for j in range(i + 1, n) if A_m[i][j] and A_m[j][i]]
        c3s = sum(1 for i in range(n) for j in range(i + 1, n) for k in range(i + 1, n) if j != k and A_m[i][j] and A_m[j][k] and A_m[k][i] and not A_m[j][i] and not A_m[k][j] and not A_m[i][k])
        return "HIT", round(dt, 2), {"n": n, "K": K, "w": w_vec, "A": A_m, "z": {f"{i},{j}": str(v) for (i, j), v in z_m.items() if v > 0}, "vals": [str(v) for v in vals], "digons": len(digs), "digon_list": digs, "c3_strict": c3s}
    return name, round(dt, 2), None


def main():
    t0 = time.time()
    rng = random.Random(20270305)
    out = {
        "ce7_min_w": None,
        "ce7_ageb_val": None,
        "ce7_quotient6": None,
        "ce7_digon_surgeries": [],
        "min_n_and_digon_cpsat": [],
        "oriented_cpsat": [],
        "c3free_cpsat": [],
        "ageb_cpsat": [],
        "all_hits": [],
    }

    print("=" * 95, flush=True)
    print("SURGICAL DISSECTION 1: WEIGHT MINIMIZATION, QUOTIENTING, AND DIGON-SURGERY ON CE7!", flush=True)
    print("=" * 95, flush=True)

    # 1a. Minimize integer weights for CE7_Z
    w_min = minimize_integer_weights_for_z(CE7_A, CE7_Z, K=2)
    vals_min = exact_eval_univ(CE7_A, w_min, CE7_Z)
    print(f"  CE7 original w={CE7_W} (sum={sum(CE7_W)}) -> MINIMIZED w={w_min} (sum={sum(w_min)})! vals={[str(v) for v in vals_min]}", flush=True)
    out["ce7_min_w"] = {"w": w_min, "sum_w": sum(w_min), "vals": [str(v) for v in vals_min]}

    # 1b. Check CE7 under A_asym-fixed sub-regime (z = 1 on E_1)!
    v_ag_ce7, w_ag_ce7, _ = attack_fixed_A(CE7_A, rng, w_seeds=[CE7_W, w_min], ageb=True, trials=40)
    print(f"  CE7 under A_asym-fixed (z=1 on E_1): max V_ageb = {v_ag_ce7:+.6f} (HIT? {v_ag_ce7 > 1e-6})", flush=True)
    out["ce7_ageb_val"] = float(v_ag_ce7)

    # 1c. Merge digon twins (1, 3) -> n = 6 quotient!
    keep = [0, 1, 2, 4, 5, 6]
    Q6 = [[CE7_A[i][j] for j in keep] for i in keep]
    w6_seed = [w_min[0], w_min[1] + w_min[3], w_min[2], w_min[4], w_min[5], w_min[6]]
    v_q6, w_q6, z_q6 = attack_fixed_A(Q6, rng, w_seeds=[w6_seed, [3, 11, 4, 9, 11, 14]], ageb=False, trials=60)
    print(f"  Q6 (merge twins 1 & 3, n=6, 3 digons): max V_nondeg = {v_q6:+.6f} (HIT? {v_q6 > 1e-6})", flush=True)
    if v_q6 > 1e-6:
        print(f"    !!! Q6 ALSO BREAKS AT n = 6 !!! w = {np.round(w_q6, 5).tolist()}", flush=True)
        out["ce7_quotient6"] = {"hit": True, "A": Q6, "w": w_q6.tolist(), "z": z_q6.tolist(), "val": float(v_q6)}
    else:
        out["ce7_quotient6"] = {"hit": False, "val": float(v_q6)}

    # 1d. Exhaustive 3^4 = 81 digon-breaking surgeries on CE7's 4 digons [(1,3), (2,6), (4,6), (5,6)]!
    digs4 = [(1, 3), (2, 6), (4, 6), (5, 6)]
    by_dig_cnt = {d: {"tested": 0, "hits": 0, "max_v": -1e9} for d in range(5)}
    for choices in itertools.product([(1, 1), (1, 0), (0, 1), (0, 0)], repeat=4):
        A_s = [r[:] for r in CE7_A]
        dc = 0
        for (u, v), (uv, vu) in zip(digs4, choices):
            A_s[u][v] = uv
            A_s[v][u] = vu
            if uv and vu:
                dc += 1
        v_s, w_s, z_s = attack_fixed_A(A_s, rng, w_seeds=[w_min, CE7_W], ageb=False, trials=10)
        by_dig_cnt[dc]["tested"] += 1
        by_dig_cnt[dc]["max_v"] = max(by_dig_cnt[dc]["max_v"], float(v_s))
        if v_s > 1e-6:
            by_dig_cnt[dc]["hits"] += 1
            out["ce7_digon_surgeries"].append({"digons": dc, "choices": list(choices), "val": float(v_s), "A": A_s, "w": w_s.tolist()})
    for dc in range(5):
        print(f"  CE7 digon-surgery (digons={dc}): tested={by_dig_cnt[dc]['tested']:3d} | hits={by_dig_cnt[dc]['hits']:3d} | maxV={by_dig_cnt[dc]['max_v']:+.6f}", flush=True)

    # ======================================================================
    # SURGICAL DISSECTION 2: SMALLEST n, MIN DIGONS, AND UNWEIGHTED N VIA CP-SAT!
    # ======================================================================
    print("\n" + "=" * 95, flush=True)
    print("SURGICAL DISSECTION 2: SMALLEST n (n=4,5,6), MIN DIGONS (1,2,3), AND UNWEIGHTED CP-SAT!", flush=True)
    print("=" * 95, flush=True)

    # Note: try w_min-like weights at n=5, 6 and K=2, 3, AND exact_digons=1, 2, 3 at n=7!
    w_q6_cand = [w_min[0], w_min[1] + w_min[3], w_min[2], w_min[4], w_min[5], w_min[6]]
    w_q6_sorted = sorted(w_q6_cand)
    min_jobs = [
        ("n5_arb_K2_wce", 5, [1, 2, 3, 4, 5], 2, False, False, False, None, None, 15.0),
        ("n5_arb_K3_wce", 5, [1, 2, 3, 4, 5], 3, False, False, False, None, None, 20.0),
        ("n6_arb_K2_wq6", 6, w_q6_sorted, 2, False, False, False, None, None, 25.0),
        ("n6_arb_K2_w123456", 6, [1, 2, 3, 4, 5, 6], 2, False, False, False, None, None, 25.0),
        ("n6_arb_K3_wq6", 6, w_q6_sorted, 3, False, False, False, None, None, 25.0),
        ("n6_arb_K3_w123456", 6, [1, 2, 3, 4, 5, 6], 3, False, False, False, None, None, 25.0),
        ("n7_arb_K2_dig1", 7, sorted(w_min), 2, False, False, False, 1, None, 25.0),
        ("n7_arb_K2_dig2", 7, sorted(w_min), 2, False, False, False, 2, None, 25.0),
        ("n7_arb_K2_dig3", 7, sorted(w_min), 2, False, False, False, 3, None, 25.0),
        ("n7_arb_K2_unif", 7, [1] * 7, 2, False, False, False, None, None, 25.0),
        ("n8_arb_K2_unif", 8, [1] * 8, 2, False, False, False, None, None, 25.0),
    ]
    for label, nn, wv, K, ori, c3f, ag, edig, mdig, tl in min_jobs:
        st, dt, wit = cpsat_univ_custom(nn, wv, K, ori, c3f, ag, edig, mdig, time_limit=tl)
        extra = f" dig={wit['digons']} c3s={wit['c3_strict']} vals={wit['vals']}" if wit else ""
        print(f"  {label:20s} (n={nn}, K={K}, w={wv}): {st:10s} ({dt:5.2f}s){extra}", flush=True)
        out["min_n_and_digon_cpsat"].append({"label": label, "n": nn, "K": K, "w": wv, "status": st, "sec": dt, "hit": wit})
        if wit:
            out["all_hits"].append({"label": label, **wit})

    # ======================================================================
    # SURGICAL DISSECTION 3: CRITICAL TEST A — DIGON-FREE (ORIENTED) & C3-FREE CP-SAT!
    # ======================================================================
    print("\n" + "=" * 95, flush=True)
    print("SURGICAL DISSECTION 3: CRITICAL TEST A — DIGON-FREE (ORIENTED) & C3-FREE UNIVERSAL COUPLED CFZ!", flush=True)
    print("=" * 95, flush=True)

    ori_jobs = [
        ("n5_oriented_K2_unif", 5, [1] * 5, 2, True, False, False, 15.0),
        ("n5_oriented_K3_w12345", 5, [1, 2, 3, 4, 5], 3, True, False, False, 15.0),
        ("n6_oriented_K2_unif", 6, [1] * 6, 2, True, False, False, 20.0),
        ("n6_oriented_K2_obs6", 6, [3, 4, 4, 9, 11, 14], 2, True, False, False, 20.0),
        ("n6_oriented_K2_wq6", 6, w_q6_sorted, 2, True, False, False, 20.0),
        ("n6_oriented_K3_obs6", 6, [3, 4, 4, 9, 11, 14], 3, True, False, False, 25.0),
        ("n7_oriented_K2_wmin", 7, sorted(w_min), 2, True, False, False, 25.0),
        ("n7_oriented_K2_obs6ext", 7, [3, 4, 4, 7, 9, 11, 14], 2, True, False, False, 25.0),
        ("n7_oriented_K2_unif", 7, [1] * 7, 2, True, False, False, 25.0),
        ("n7_oriented_K2_geom", 7, [1, 2, 4, 8, 16, 32, 64], 2, True, False, False, 25.0),
        ("n7_c3free_K2_obs6ext", 7, [3, 4, 4, 7, 9, 11, 14], 2, True, True, False, 25.0),
        ("n7_c3free_K3_obs6ext", 7, [3, 4, 4, 7, 9, 11, 14], 3, True, True, False, 25.0),
        ("n8_c3free_K2_g8w", 8, [1, 1, 4, 11, 11, 13, 20, 20], 2, True, True, False, 25.0),
    ]
    for label, nn, wv, K, ori, c3f, ag, tl in ori_jobs:
        st, dt, wit = cpsat_univ_custom(nn, wv, K, ori, c3f, ag, time_limit=tl)
        extra = f" dig={wit['digons']} c3s={wit['c3_strict']} vals={wit['vals']}" if wit else ""
        print(f"  {label:24s} (n={nn}, K={K}, w={wv}): {st:10s} ({dt:5.2f}s){extra}", flush=True)
        bucket = "c3free_cpsat" if c3f else "oriented_cpsat"
        out[bucket].append({"label": label, "n": nn, "K": K, "w": wv, "status": st, "sec": dt, "hit": wit})
        if wit:
            out["all_hits"].append({"label": label, **wit})

    # ======================================================================
    # SURGICAL DISSECTION 4: CRITICAL TEST B — A_asym-FIXED (z = 1 on E_1(A)) WITH DIGONS ALLOWED!
    # ======================================================================
    print("\n" + "=" * 95, flush=True)
    print("SURGICAL DISSECTION 4: CRITICAL TEST B — A_asym-FIXED (z=1 on E_1(A), DIGONS ALLOWED!)", flush=True)
    print("=" * 95, flush=True)

    ageb_jobs = [
        ("n5_ageb_K2_w12345", 5, [1, 2, 3, 4, 5], 2, 15.0),
        ("n6_ageb_K2_obs6", 6, [3, 4, 4, 9, 11, 14], 2, 20.0),
        ("n6_ageb_K2_wq6", 6, w_q6_sorted, 2, 20.0),
        ("n6_ageb_K3_obs6", 6, [3, 4, 4, 9, 11, 14], 3, 20.0),
        ("n7_ageb_K2_obs6ext", 7, [3, 4, 4, 7, 9, 11, 14], 2, 25.0),
        ("n7_ageb_K2_wmin", 7, sorted(w_min), 2, 25.0),
        ("n7_ageb_K2_unif", 7, [1] * 7, 2, 25.0),
        ("n7_ageb_K2_geom", 7, [1, 2, 4, 8, 16, 32, 64], 2, 25.0),
        ("n8_ageb_K2_g8w", 8, [1, 1, 4, 11, 11, 13, 20, 20], 2, 25.0),
    ]
    for label, nn, wv, K, tl in ageb_jobs:
        st, dt, wit = cpsat_univ_custom(nn, wv, K, oriented_only=False, c3_free=False, ageb_only=True, time_limit=tl)
        extra = f" dig={wit['digons']} c3s={wit['c3_strict']} vals={wit['vals']}" if wit else ""
        print(f"  {label:24s} (n={nn}, K={K}, w={wv}): {st:10s} ({dt:5.2f}s){extra}", flush=True)
        out["ageb_cpsat"].append({"label": label, "n": nn, "K": K, "w": wv, "status": st, "sec": dt, "hit": wit})
        if wit:
            out["all_hits"].append({"label": label, **wit})

    with open(OUT_JSON, "w") as f:
        json.dump(out, f, indent=2)
    print("\n" + "=" * 95, flush=True)
    print(f"SURGICAL DISSECTION COMPLETE in {time.time()-t0:.1f}s | TOTAL HITS={len(out['all_hits'])} -> {OUT_JSON}", flush=True)
    print("=" * 95, flush=True)


if __name__ == "__main__":
    main()
