#!/usr/bin/env python3
"""W4-M1A Target 2 (RED): Nuclear Assault on Pure-Tournament `factT2`!

Three independent weapons:
  1. CP-SAT Exact Primal Search over ALL tournaments simultaneously (n = 6, 7, 8, 9, 10, 11)
     with exact integer encoding of Type-1 pointwise + Arc-summed Type-2 (allowing y up to 4*K!).
  2. Continuous `near_fail_score(T, w)` (1-homogeneous normalized primal LP max t s.t. sum z = 1)
     driving co-evolutionary hill-climbing over BOTH weights w AND tournament arc-flips (n = 6..16)!
  3. Exhaustive sweep of ALL 35 SC n=6 and ALL 353 SC n=7 tournaments with skewed weights,
     plus structured hard tournaments (T11_reg, T17, obs6^op[obs6, 1^5] perturbed, Paley_11 perturbed,
     random regular n=9, 11, 13, 15, random prime n=8..18).
"""

from __future__ import annotations

import json
import math
import os
import random
import time

import numpy as np
from ortools.sat.python import cp_model
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

from w4_m1a_tourn_census import (
    build_obs6,
    build_T11_reg,
    generate_all_tournaments_up_to,
    is_strongly_connected,
    lex_blowup,
    solve_tourn_univ,
    trans_tourn,
)

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
OUT_JSON = os.path.join(SCRIPT_DIR, "w4_m1a_factT2_red_results.json")


# ---------------------------------------------------------------------------
# Continuous Primal LP: near_fail_score(A, w) for `factT2` (and `full`)
# ---------------------------------------------------------------------------

def factT2_primal_score(A: np.ndarray, w: np.ndarray) -> tuple[float, np.ndarray | None, np.ndarray | None]:
    """Solve 1-homogeneous normalized primal LP for `factT2`:
      max t
      s.t. z_e >= 0 (e in E), sum_e z_e = 1,
           y_nk >= 0 (nk in N_non),
           Type-1: z(i, b) - y(i, k) <= 0  for all 3-cycles i -> b -> k -> i,
           Arc-summed Type-2: sum_{k: a->k->i} w_k (z(a, k) - y(i, k)) <= 0  for all arcs i -> a,
           Row payoff: t - sum_{b: i->b} w_b z(i, b) + sum_{k: k->i} w_k y(i, k) <= 0  for all i.
    Returns (t_opt, z_vec, y_vec).
    t_opt > 0  <==>  `factT2` FAILS on (A, w)!
    """
    n = A.shape[0]
    arcs = [(a, b) for a in range(n) for b in range(n) if a != b and A[a, b] == 1]
    arc_idx = {e: idx for idx, e in enumerate(arcs)}
    non_arcs = [(i, k) for i in range(n) for k in range(n) if i != k and A[i, k] == 0]
    non_idx = {e: idx for idx, e in enumerate(non_arcs)}
    m = len(arcs)
    assert m == len(non_arcs)

    # Variables: [0..m-1] = z, [m..2m-1] = y, [2m] = t
    off_z = 0
    off_y = m
    idx_t = 2 * m
    nv = 2 * m + 1

    ub_r, ub_c, ub_v = [], [], []
    row = 0

    # 1. Type-1 pointwise: z(i, b) - y(i, k) <= 0 for all i -> b -> k -> i
    for nk_i, (i, k) in enumerate(non_arcs):
        for b in range(n):
            if b != i and b != k and A[i, b] == 1 and A[b, k] == 1:
                ub_r.append(row); ub_c.append(off_z + arc_idx[(i, b)]); ub_v.append(1.0)
                ub_r.append(row); ub_c.append(off_y + nk_i); ub_v.append(-1.0)
                row += 1

    # 2. Arc-summed Type-2: for every arc i -> a
    for (i, a) in arcs:
        ks = [k for k in range(n) if k != i and k != a and A[a, k] == 1 and A[k, i] == 1]
        if ks:
            for k in ks:
                wk = float(w[k])
                ub_r.append(row); ub_c.append(off_z + arc_idx[(a, k)]); ub_v.append(wk)
                ub_r.append(row); ub_c.append(off_y + non_idx[(i, k)]); ub_v.append(-wk)
            row += 1

    # 3. Row payoff: t - sum_{b: i->b} w_b z(i, b) + sum_{k: k->i} w_k y(i, k) <= 0
    for i in range(n):
        ub_r.append(row); ub_c.append(idx_t); ub_v.append(1.0)
        for j in range(n):
            if j == i:
                continue
            wj = float(w[j])
            if A[i, j] == 1:
                ub_r.append(row); ub_c.append(off_z + arc_idx[(i, j)]); ub_v.append(-wj)
            else:
                ub_r.append(row); ub_c.append(off_y + non_idx[(i, j)]); ub_v.append(wj)
        row += 1

    A_ub = csc_matrix((ub_v, (ub_r, ub_c)), shape=(row, nv))
    b_ub = np.zeros(row)

    # Equality: sum_e z_e = 1
    A_eq = csc_matrix((np.ones(m), (np.zeros(m, dtype=int), np.arange(m))), shape=(1, nv))
    b_eq = np.array([1.0])

    bounds = [(0.0, None)] * (2 * m) + [(None, None)]
    c = np.zeros(nv)
    c[idx_t] = -1.0  # maximize t

    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
    if not res.success:
        return -1e9, None, None
    return float(res.x[idx_t]), res.x[:m], res.x[m : 2 * m]


# ---------------------------------------------------------------------------
# Weapon 1: CP-SAT Exact All-Tournament Primal Search for `factT2` Failure
# ---------------------------------------------------------------------------

def cpsat_factT2_tourn(
    n: int,
    w_vec: list[int],
    K: int = 2,
    y_mult: int = 3,
    time_limit: float = 20.0,
) -> tuple[str, float, dict | None]:
    """Exact CP-SAT search over ALL n-vertex tournaments simultaneously for a `factT2` counterexample!"""
    model = cp_model.CpModel()
    # Tournament vars: a[i][j] for i < j, and a[j][i] = a[i][j].negated()
    a = [[None] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            v = model.new_bool_var(f"a_{i}_{j}")
            a[i][j] = v
            a[j][i] = v.negated()

    # Necessary condition: every vertex has out-degree >= 1 and in-degree >= 1 (else row payoff <= 0!)
    for i in range(n):
        outs = [a[i][j] for j in range(n) if j != i]
        model.add(sum(outs) >= 1)
        model.add(sum(outs) <= n - 2)

    # Symmetry breaking for equal weights
    for i in range(n - 1):
        if w_vec[i] == w_vec[i + 1]:
            oi = sum(a[i][j] for j in range(n) if j != i)
            oi1 = sum(a[i + 1][j] for j in range(n) if j != i + 1)
            model.add(oi <= oi1)

    y_max = y_mult * K
    z = [[None] * n for _ in range(n)]
    y = [[None] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            zv = model.new_int_var(0, K, f"z_{i}_{j}")
            model.add(zv == 0).only_enforce_if(a[i][j].negated())
            z[i][j] = zv
            yv = model.new_int_var(0, y_max, f"y_{i}_{j}")
            model.add(yv == 0).only_enforce_if(a[i][j])
            y[i][j] = yv

    # Type-1 pointwise: for all distinct (i, b, k), if i->b and b->k and k->i: y[i][k] >= z[i][b]
    for i in range(n):
        for b in range(n):
            if b == i:
                continue
            for k in range(n):
                if k == i or k == b:
                    continue
                model.add(y[i][k] >= z[i][b]).only_enforce_if([a[i][b], a[b][k], a[i][k].negated()])

    # Arc-summed Type-2: for every ordered pair i != a, if i -> a:
    #   sum_{k != i, a} w[k] * 1[a->k and k->i] * (z[a][k] - y[i][k]) <= 0
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            terms = []
            for k in range(n):
                if k == i or k == j:
                    continue
                # b_ijk <=> (j->k and k->i)
                bvar = model.new_bool_var(f"c_{i}_{j}_{k}")
                model.add_bool_and([a[j][k], a[k][i]]).only_enforce_if(bvar)
                model.add_bool_or([a[j][k].negated(), a[k][i].negated()]).only_enforce_if(bvar.negated())
                dvar = model.new_int_var(-y_max, K, f"d_{i}_{j}_{k}")
                model.add(dvar == z[j][k] - y[i][k]).only_enforce_if(bvar)
                model.add(dvar == 0).only_enforce_if(bvar.negated())
                terms.append(w_vec[k] * dvar)
            model.add(sum(terms) <= 0).only_enforce_if(a[i][j])

    # Row payoff >= 1 at EVERY vertex!
    for i in range(n):
        row_expr = sum(w_vec[j] * (z[i][j] - y[i][j]) for j in range(n) if j != i)
        model.add(row_expr >= 1)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = 4
    t0 = time.time()
    st = solver.solve(model)
    dt = round(time.time() - t0, 2)
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        A_m = [[1 if i == j else int(solver.value(a[i][j])) for j in range(n)] for i in range(n)]
        z_m = {f"{i},{j}": int(solver.value(z[i][j])) for i in range(n) for j in range(n) if i != j and solver.value(z[i][j]) > 0}
        y_m = {f"{i},{j}": int(solver.value(y[i][j])) for i in range(n) for j in range(n) if i != j and solver.value(y[i][j]) > 0}
        return "HIT", dt, {"n": n, "K": K, "w": w_vec, "A": A_m, "z": z_m, "y": y_m}
    return solver.status_name(st), dt, None


# ---------------------------------------------------------------------------
# Helpers for Structured Tournaments
# ---------------------------------------------------------------------------

def build_paley(p: int) -> np.ndarray:
    qr = {(x * x) % p for x in range(1, p)}
    A = np.eye(p, dtype=int)
    for i in range(p):
        for j in range(p):
            if i != j and (j - i) % p in qr:
                A[i, j] = 1
    return A


def build_random_regular_tournament(n: int, rng: random.Random) -> np.ndarray:
    assert n % 2 == 1
    A = np.eye(n, dtype=int)
    half = (n - 1) // 2
    for i in range(n):
        for s in range(1, half + 1):
            A[i, (i + s) % n] = 1
    # Random 3-cycle reversals preserve regularity!
    for _ in range(n * n * 4):
        i, j, k = rng.sample(range(n), 3)
        if A[i, j] and A[j, k] and A[k, i]:
            A[i, j] = A[j, k] = A[k, i] = 0
            A[j, i] = A[k, j] = A[i, k] = 1
    return A


def random_tournament(n: int, rng: random.Random, bias: float = 0.0) -> np.ndarray:
    A = np.eye(n, dtype=int)
    scores = [rng.gauss(0, bias) for _ in range(n)] if bias > 0 else [0.0] * n
    for i in range(n):
        for j in range(i + 1, n):
            p_ij = 1.0 / (1.0 + math.exp(-(scores[i] - scores[j])))
            if rng.random() < p_ij:
                A[i, j] = 1
            else:
                A[j, i] = 1
    return A


def flip_arc(A: np.ndarray, u: int, v: int) -> np.ndarray:
    B = A.copy()
    B[u, v], B[v, u] = B[v, u], B[u, v]
    return B


def main():
    t0 = time.time()
    results = {"cpsat": [], "exhaustive_n6_n7": {}, "structured_and_evo": [], "hits": []}

    # =========================================================================
    # WEAPON 1: CP-SAT EXACT SEARCH OVER ALL TOURNAMENTS (n = 6..10)
    # =========================================================================
    print("=" * 90)
    print("WEAPON 1: CP-SAT EXACT ALL-TOURNAMENT SEARCH FOR `factT2` FAILURE (n = 6..10)")
    print("=" * 90)
    cpsat_jobs = [
        ("n6_unif_K2", 6, [1] * 6, 2, 3, 10.0),
        ("n6_obs6w_K2", 6, [3, 4, 4, 9, 11, 14], 2, 3, 15.0),
        ("n6_skew_K3", 6, [1, 2, 3, 5, 8, 13], 3, 3, 15.0),
        ("n7_unif_K2", 7, [1] * 7, 2, 3, 15.0),
        ("n7_skew_K2", 7, [1, 2, 3, 5, 7, 11, 17], 2, 3, 20.0),
        ("n7_skew_K3", 7, [1, 2, 4, 7, 11, 16, 23], 3, 3, 20.0),
        ("n8_unif_K2", 8, [1] * 8, 2, 3, 20.0),
        ("n8_skew_K2", 8, [1, 2, 3, 4, 7, 11, 15, 22], 2, 3, 25.0),
        ("n8_geom_K2", 8, [1, 2, 4, 8, 16, 32, 64, 128], 2, 3, 20.0),
        ("n9_unif_K2", 9, [1] * 9, 2, 3, 20.0),
        ("n9_skew_K2", 9, [1, 2, 3, 5, 7, 9, 13, 17, 25], 2, 3, 25.0),
        ("n10_unif_K2", 10, [1] * 10, 2, 2, 20.0),
        ("n10_skew_K2", 10, [1, 1, 2, 3, 5, 7, 11, 15, 21, 30], 2, 2, 25.0),
    ]
    for label, nn, wv, K, ym, tl in cpsat_jobs:
        st, dt, wit = cpsat_factT2_tourn(nn, wv, K=K, y_mult=ym, time_limit=tl)
        print(f"  {label:14s} (n={nn:2d}, K={K}): {st:10s} ({dt:5.2f}s)")
        results["cpsat"].append({"label": label, "n": nn, "K": K, "w": wv, "status": st, "sec": dt, "hit": wit})
        if wit is not None:
            print(f"    *** FACT-T2 TOURNAMENT BREAK FOUND BY CP-SAT!! {label} ***")
            results["hits"].append({"source": f"cpsat:{label}", **wit})

    # =========================================================================
    # WEAPON 2: EXHAUSTIVE WEIGHTED SWEEP ON ALL SC n=6 (35) & ALL SC n=7 (353)
    # =========================================================================
    print("\n" + "=" * 90)
    print("WEAPON 2: EXHAUSTIVE WEIGHTED `factT2` SWEEP ON ALL SC n=6 (35) & ALL SC n=7 (353)")
    print("=" * 90)
    rng = random.Random(20270420)
    all_T = generate_all_tournaments_up_to(7)
    for nn in [6, 7]:
        sc_list = [A for A in all_T[nn] if is_strongly_connected(A)]
        trials_per = 30 if nn == 6 else 10
        max_score = -1e9
        fails = 0
        for idx, A in enumerate(sc_list):
            for tr in range(trials_per):
                scale = rng.choice([1.0, 3.0, 6.0, 10.0])
                w = np.array([math.exp(rng.uniform(-scale, scale)) for _ in range(nn)])
                w /= w.sum()
                r = solve_tourn_univ(A, w, factorize_type2=True)
                if r["defect"] > 1e-7:
                    fails += 1
                    print(f"  *** HIT n={nn} idx={idx} tr={tr} defect={r['defect']:.4e} ***")
                    results["hits"].append({"source": f"exh_n{nn}_{idx}", "A": A.tolist(), "w": w.tolist(), "defect": r["defect"]})
                # Also sample primal score on first trial
                if tr == 0:
                    sc_val, _, _ = factT2_primal_score(A, w)
                    if sc_val > max_score:
                        max_score = sc_val
        print(f"  n={nn}: {len(sc_list)} SC tournaments x {trials_per} harsh weights = {len(sc_list)*trials_per} trials | "
              f"factT2 fails = {fails} | max primal score = {max_score:.4e}")
        results["exhaustive_n6_n7"][str(nn)] = {
            "sc_count": len(sc_list),
            "trials": len(sc_list) * trials_per,
            "fails": fails,
            "max_primal_score": max_score,
        }

    # =========================================================================
    # WEAPON 3: CO-EVOLUTIONARY (GRAPH + WEIGHT) HUNT USING CONTINUOUS PRIMAL SCORE (n = 7..17)
    # =========================================================================
    print("\n" + "=" * 90)
    print("WEAPON 3: CO-EVOLUTIONARY (GRAPH + WEIGHT) `factT2` HUNT (n = 7..17) + HARD STRUCTURED HOSTS")
    print("=" * 90)
    obs6 = build_obs6()
    obs6_op = obs6.T.copy()
    T11 = build_T11_reg()
    T17 = lex_blowup(T11, [trans_tourn(7)] + [trans_tourn(1)] * 10)
    I1 = np.array([[1]], dtype=int)
    G11_mod = lex_blowup(obs6_op, [obs6, I1, I1, I1, I1, I1])
    Pal11 = build_paley(11)

    # First test structured hosts with heavy evolutionary weight optimization using factT2_primal_score
    hosts = [
        ("T11_reg", T11),
        ("G11_flip1", flip_arc(G11_mod, 0, 6)),
        ("G11_flip2", flip_arc(flip_arc(G11_mod, 0, 6), 1, 7)),
        ("G11_flip3", flip_arc(flip_arc(flip_arc(G11_mod, 0, 6), 1, 7), 2, 8)),
        ("Pal11_flip2", flip_arc(flip_arc(Pal11, 0, 1), 2, 5)),
        ("RandReg9", build_random_regular_tournament(9, rng)),
        ("RandReg11", build_random_regular_tournament(11, rng)),
        ("RandReg13", build_random_regular_tournament(13, rng)),
        ("RandReg15", build_random_regular_tournament(15, rng)),
        ("T17_blowup", T17),
    ]
    for name, A in hosts:
        n = A.shape[0]
        best_def = 0.0
        best_t = -1e9
        best_w = None
        n_evals = 80 if n <= 13 else 30
        for restart in range(max(4, n_evals // 10)):
            sc = rng.choice([0.0, 2.0, 5.0, 9.0])
            w = np.array([math.exp(rng.uniform(-sc, sc)) for _ in range(n)])
            w /= w.sum()
            t_val, _, _ = factT2_primal_score(A, w)
            if t_val > best_t:
                best_t = t_val
                best_w = w.copy()
            for step in range(9):
                w2 = w * np.exp(np.array([rng.gauss(0, 1.0) for _ in range(n)]))
                w2 /= w2.sum()
                t2, _, _ = factT2_primal_score(A, w2)
                if t2 > t_val + 1e-12:
                    t_val = t2
                    w = w2
                    if t_val > best_t:
                        best_t = t_val
                        best_w = w.copy()
            if best_t > 1e-7:
                r = solve_tourn_univ(A, best_w, factorize_type2=True)
                best_def = max(best_def, r["defect"])
        r_chk = solve_tourn_univ(A, best_w, factorize_type2=True)
        best_def = max(best_def, r_chk["defect"])
        print(f"  [{name:12s}] (n={n:2d}): best primal t = {best_t:+.4e} | dual factT2 defect = {best_def:.4e}")
        results["structured_and_evo"].append({"host": name, "n": n, "best_t": best_t, "best_defect": best_def})
        if best_t > 1e-7 or best_def > 1e-7:
            rf = solve_tourn_univ(A, best_w)
            print(f"    *** BREAK ON {name}!! factT2_t={best_t:.4e}, factT2_def={best_def:.4e}, full_def={rf['defect']:.2e} ***")
            results["hits"].append({"source": f"host:{name}", "A": A.tolist(), "w": best_w.tolist(), "t": best_t, "defect": best_def})

    # Now co-evolve BOTH graph arcs AND weights for n = 8, 9, 10, 11, 12, 14!
    print("\n  --- Co-evolutionary (Tournament + Weight) Search ---")
    for n in [8, 9, 10, 11, 12, 14]:
        best_t = -1e9
        best_def = 0.0
        best_pair = None
        restarts = 15 if n <= 11 else 8
        steps = 25 if n <= 11 else 15
        for rs in range(restarts):
            A = build_random_regular_tournament(n, rng) if (n % 2 == 1 and rs % 2 == 0) else random_tournament(n, rng, rng.choice([0.0, 0.5, 1.0]))
            w = np.array([math.exp(rng.uniform(-4.0, 4.0)) for _ in range(n)])
            w /= w.sum()
            t_cur, _, _ = factT2_primal_score(A, w)
            for st in range(steps):
                if rng.random() < 0.5:
                    # Flip 1 or 2 arcs
                    u, v = rng.sample(range(n), 2)
                    A2 = flip_arc(A, u, v)
                    w2 = w
                else:
                    A2 = A
                    w2 = w * np.exp(np.array([rng.gauss(0, 0.9) for _ in range(n)]))
                    w2 /= w2.sum()
                t2, _, _ = factT2_primal_score(A2, w2)
                if t2 >= t_cur - 1e-12:
                    t_cur, A, w = t2, A2, w2
                if t_cur > best_t:
                    best_t = t_cur
                    best_pair = (A.copy(), w.copy())
                if t_cur > 1e-7:
                    break
            if best_t > 1e-7:
                break
        if best_pair is not None:
            best_def = solve_tourn_univ(best_pair[0], best_pair[1], factorize_type2=True)["defect"]
        print(f"  Co-evo n={n:2d} ({restarts}x{steps} evals): best primal t = {best_t:+.4e} | dual factT2 defect = {best_def:.4e}")
        results["structured_and_evo"].append({"host": f"coevo_n{n}", "n": n, "best_t": best_t, "best_defect": best_def})
        if best_t > 1e-7 or best_def > 1e-7:
            A_h, w_h = best_pair
            rf = solve_tourn_univ(A_h, w_h)
            print(f"    *** CO-EVO BREAK AT n={n}!! t={best_t:.4e}, factT2_def={best_def:.4e}, full_def={rf['defect']:.2e} ***")
            results["hits"].append({"source": f"coevo_n{n}", "A": A_h.tolist(), "w": w_h.tolist(), "t": best_t, "defect": best_def})

    with open(OUT_JSON, "w", encoding="utf-8") as f:
        json.dump(results, f, indent=2)
    print(f"\nSaved {OUT_JSON}. Total hits: {len(results['hits'])}. Total time: {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
