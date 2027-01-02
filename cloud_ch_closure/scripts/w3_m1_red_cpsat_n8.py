#!/usr/bin/env python3
"""W3-M1-RED — Task 1B: Upgraded Joint-Graph CP-SAT Push to n = 8 for Universal Coupled CFZ!

Upgrades over Wave-2 CP-SAT:
  1. Tight linear variable bounds z[i][j] <= K*(1 - a[j][i]), y[i][k] <= K*(1 - a[i][k]).
  2. Exact 100%-lossless structural cuts:
       - Every vertex i has >= 1 asymmetric out-arc (e1[i][j] = (a[i][j] & ~a[j][i])),
         because non-edges contribute w_j*(z_ij - y_ij) <= 0 and digons contribute 0!
       - Every vertex i has sum_j z[i][j] >= 1 (so in-degree <= n - 2).
       - For K = 2: unconditional CFZ (k = 1) rules out binary z in {0, 1} or {0, 2},
         so ANY K = 2 counterexample MUST have at least one edge with z == 1 AND at least one with z == 2!
       - Lexicographic (out_deg, in_deg) symmetry breaking on equal-weight blocks.
  3. Dedicated Tournament, Digon-Rich, Oriented-with-C3, and Arbitrary Reflexive regimes on n = 7, 8
     at K = 2, 3 across uniform, 2-tier, geometric, obs6-like, and G8_marc-like weights!
  4. Every SAT hit is immediately cross-checked in 100% exact Fraction arithmetic!
"""

from __future__ import annotations

import json
import os
import time
from fractions import Fraction

from ortools.sat.python import cp_model

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
OUT_JSON = os.path.join(SCRIPT_DIR, "w3_m1_red_cpsat_n8_results.json")


def exact_verify_univ_cfz(A_refl: list[list[int]], w_int: list[int], z_frac: dict[tuple[int, int], Fraction]) -> list[Fraction]:
    n = len(A_refl)
    E = {(i, j) for i in range(n) for j in range(n) if i != j and A_refl[j][i] == 0}
    vals: list[Fraction] = []
    for i in range(n):
        pos = Fraction(0)
        for j in range(n):
            if (i, j) in E:
                pos += Fraction(w_int[j]) * z_frac[(i, j)]
        neg = Fraction(0)
        for k in range(n):
            if A_refl[i][k] == 1:
                continue
            cands = []
            for j in range(n):
                if A_refl[i][j] == 1 and (j, k) in E:
                    cands.append(z_frac[(j, k)])
                if (i, j) in E and A_refl[j][k] == 1:
                    cands.append(z_frac[(i, j)])
            if cands:
                neg += Fraction(w_int[k]) * max(cands)
        vals.append(pos - neg)
    return vals


def solve_univ_cfz_cpsat(
    n: int,
    w_vec: list[int],
    K: int = 2,
    regime: str = "arbitrary",
    time_limit: float = 30.0,
    workers: int = 3,
):
    """Joint (reflexive A, z in {0..K}) CP-SAT search for Universal Coupled CFZ failure."""
    model = cp_model.CpModel()

    # Off-diagonal adjacency booleans a[i][j]
    a = [[None] * n for _ in range(n)]
    if regime == "tournament":
        for i in range(n):
            for j in range(i + 1, n):
                v = model.new_bool_var(f"a_{i}_{j}")
                a[i][j] = v
                a[j][i] = v.negated()
    else:
        for i in range(n):
            for j in range(n):
                if i != j:
                    a[i][j] = model.new_bool_var(f"a_{i}_{j}")

    # Regime constraints
    if regime in ("oriented", "oriented_c3", "oriented_c3_dense"):
        for i in range(n):
            for j in range(i + 1, n):
                model.add(a[i][j] + a[j][i] <= 1)

    if regime in ("digon_rich", "digon_heavy"):
        dig_vars = []
        for i in range(n):
            for j in range(i + 1, n):
                d = model.new_bool_var(f"dig_{i}_{j}")
                model.add_bool_and([a[i][j], a[j][i]]).only_enforce_if(d)
                model.add_bool_or([a[i][j].negated(), a[j][i].negated()]).only_enforce_if(d.negated())
                dig_vars.append(d)
        min_digs = 4 if regime == "digon_rich" else 10
        model.add(sum(dig_vars) >= min_digs)

    if regime in ("oriented_c3", "oriented_c3_dense"):
        # Require at least one directed 3-cycle!
        c3_vars = []
        for i in range(n):
            for j in range(i + 1, n):
                for k in range(i + 1, n):
                    if j == k:
                        continue
                    c = model.new_bool_var(f"c3_{i}_{j}_{k}")
                    model.add_bool_and([a[i][j], a[j][k], a[k][i]]).only_enforce_if(c)
                    model.add_bool_or([a[i][j].negated(), a[j][k].negated(), a[k][i].negated()]).only_enforce_if(c.negated())
                    c3_vars.append(c)
        model.add(sum(c3_vars) >= (1 if regime == "oriented_c3" else 6))
        if regime == "oriented_c3_dense":
            model.add(sum(a[i][j] for i in range(n) for j in range(n) if i != j) >= 20)

    # Lossless asymmetric out-arc cut: every vertex i must have >= 1 asymmetric out-arc!
    for i in range(n):
        if regime == "tournament":
            model.add(sum(a[i][j] for j in range(n) if j != i) >= 1)
            model.add(sum(a[i][j] for j in range(n) if j != i) <= n - 2)
        else:
            e1_row = []
            for j in range(n):
                if i == j:
                    continue
                e1 = model.new_bool_var(f"e1_{i}_{j}")
                model.add_bool_and([a[i][j], a[j][i].negated()]).only_enforce_if(e1)
                model.add_bool_or([a[i][j].negated(), a[j][i]]).only_enforce_if(e1.negated())
                e1_row.append(e1)
            model.add(sum(e1_row) >= 1)

    # Symmetry breaking on consecutive equal-weight vertices via (out_deg, in_deg) lex order
    for i in range(n - 1):
        if w_vec[i] == w_vec[i + 1]:
            oi = sum(a[i][j] for j in range(n) if j != i)
            oi1 = sum(a[i + 1][j] for j in range(n) if j != i + 1)
            ii = sum(a[j][i] for j in range(n) if j != i)
            ii1 = sum(a[j][i + 1] for j in range(n) if j != i + 1)
            model.add(n * oi + ii <= n * oi1 + ii1)

    # Fractional z[i][j] in {0..K} and epigraph y[i][k] in {0..K}
    z = [[None] * n for _ in range(n)]
    y = [[None] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            zv = model.new_int_var(0, K, f"z_{i}_{j}")
            if regime == "tournament":
                # a[j][i] == ~a[i][j], so z[i][j] <= K * a[i][j]
                model.add(zv <= K * a[i][j])
            else:
                model.add(zv <= K * (1 - a[j][i]))
            z[i][j] = zv

            yv = model.new_int_var(0, K, f"y_{i}_{j}")
            model.add(yv <= K * (1 - a[i][j]))
            y[i][j] = yv

    # Exact epigraph constraints when a[i][k] == 0
    for i in range(n):
        for k in range(n):
            if i == k:
                continue
            if regime != "tournament":
                model.add(y[i][k] >= z[i][k]).only_enforce_if(a[i][k].negated())
            for j in range(n):
                if j == i or j == k:
                    continue
                model.add(y[i][k] >= z[j][k]).only_enforce_if([a[i][j], a[i][k].negated()])
                model.add(y[i][k] >= z[i][j]).only_enforce_if([a[j][k], a[i][k].negated()])

    # Unconditional CFZ (k=1) non-binary cut for K = 2:
    # Any K=2 counterexample MUST use both value 1 AND value 2!
    if K == 2:
        has_one = []
        has_two = []
        for i in range(n):
            for j in range(n):
                if i == j:
                    continue
                b1 = model.new_bool_var(f"is1_{i}_{j}")
                model.add(z[i][j] == 1).only_enforce_if(b1)
                model.add(z[i][j] != 1).only_enforce_if(b1.negated())
                has_one.append(b1)
                b2 = model.new_bool_var(f"is2_{i}_{j}")
                model.add(z[i][j] == 2).only_enforce_if(b2)
                model.add(z[i][j] != 2).only_enforce_if(b2.negated())
                has_two.append(b2)
        model.add_bool_or(has_one)
        model.add_bool_or(has_two)

    # Strict violation UnivCFZ_i >= 1 for ALL i in {0..n-1}!
    for i in range(n):
        expr = sum(w_vec[j] * z[i][j] for j in range(n) if j != i) - sum(
            w_vec[k] * y[i][k] for k in range(n) if k != i
        )
        model.add(expr >= 1)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = workers
    t_start = time.time()
    status = solver.solve(model)
    dt = time.time() - t_start
    st_name = solver.status_name(status)

    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        A_refl = [[1 if i == j else int(solver.value(a[i][j])) for j in range(n)] for i in range(n)]
        z_frac = {
            (i, j): Fraction(solver.value(z[i][j]), K)
            for i in range(n)
            for j in range(n)
            if i != j and A_refl[j][i] == 0
        }
        vals = exact_verify_univ_cfz(A_refl, w_vec, z_frac)
        assert min(vals) > 0, f"CP-SAT exact verification mismatch: {vals}"
        return {
            "status": "HIT",
            "sec": round(dt, 2),
            "A": A_refl,
            "z": {f"{i},{j}": str(v) for (i, j), v in z_frac.items() if v > 0},
            "vals": [str(v) for v in vals],
        }
    return {
        "status": st_name,
        "sec": round(dt, 2),
        "branches": int(solver.num_branches),
        "conflicts": int(solver.num_conflicts),
    }


def main():
    t0 = time.time()
    jobs = [
        # --- n = 7 closure (tournaments & arbitrary) ---
        (7, "tournament", 2, "unif", [1, 1, 1, 1, 1, 1, 1], 25.0),
        (7, "tournament", 2, "2tier", [1, 1, 1, 1, 3, 3, 3], 25.0),
        (7, "tournament", 2, "geom", [1, 2, 4, 8, 16, 32, 64], 25.0),
        (7, "tournament", 2, "obs6_ext", [3, 4, 4, 7, 9, 11, 14], 25.0),
        (7, "tournament", 3, "unif", [1, 1, 1, 1, 1, 1, 1], 25.0),
        (7, "tournament", 3, "geom", [1, 2, 4, 8, 16, 32, 64], 25.0),
        (7, "digon_rich", 2, "unif", [1, 1, 1, 1, 1, 1, 1], 25.0),
        (7, "digon_rich", 2, "geom", [1, 2, 4, 8, 16, 32, 64], 25.0),
        (7, "arbitrary", 2, "obs6_ext", [3, 4, 4, 7, 9, 11, 14], 25.0),
        # --- n = 8 TOURNAMENTS (K = 2, 3) ---
        (8, "tournament", 2, "unif", [1, 1, 1, 1, 1, 1, 1, 1], 30.0),
        (8, "tournament", 2, "2tier", [1, 1, 1, 1, 3, 3, 3, 3], 30.0),
        (8, "tournament", 2, "geom", [1, 2, 4, 8, 16, 32, 64, 128], 30.0),
        (8, "tournament", 2, "obs6_like", [3, 4, 4, 4, 9, 9, 11, 14], 30.0),
        (8, "tournament", 2, "g8_w", [1, 1, 4, 11, 11, 13, 20, 20], 30.0),
        (8, "tournament", 3, "unif", [1, 1, 1, 1, 1, 1, 1, 1], 30.0),
        (8, "tournament", 3, "geom", [1, 2, 4, 8, 16, 32, 64, 128], 30.0),
        (8, "tournament", 3, "obs6_like", [3, 4, 4, 4, 9, 9, 11, 14], 30.0),
        # --- n = 8 DIGON-RICH & ARBITRARY REFLEXIVE (K = 2) ---
        (8, "digon_rich", 2, "geom", [1, 2, 4, 8, 16, 32, 64, 128], 30.0),
        (8, "digon_rich", 2, "2tier", [1, 1, 1, 1, 3, 3, 3, 3], 30.0),
        (8, "digon_rich", 2, "obs6_like", [3, 4, 4, 4, 9, 9, 11, 14], 30.0),
        (8, "digon_heavy", 2, "unif", [1, 1, 1, 1, 1, 1, 1, 1], 30.0),
        (8, "digon_heavy", 2, "geom", [1, 2, 4, 8, 16, 32, 64, 128], 30.0),
        (8, "arbitrary", 2, "geom", [1, 2, 4, 8, 16, 32, 64, 128], 35.0),
        # --- n = 8 ORIENTED WITH C3 (K = 2) ---
        (8, "oriented_c3", 2, "geom", [1, 2, 4, 8, 16, 32, 64, 128], 30.0),
        (8, "oriented_c3", 2, "obs6_like", [3, 4, 4, 4, 9, 9, 11, 14], 30.0),
        (8, "oriented_c3_dense", 2, "unif", [1, 1, 1, 1, 1, 1, 1, 1], 30.0),
        (8, "oriented_c3_dense", 2, "2tier", [1, 1, 1, 1, 3, 3, 3, 3], 30.0),
    ]

    print("=" * 90, flush=True)
    print(f"W3-M1-RED JOINT-GRAPH CP-SAT PUSH TO n = 8 ({len(jobs)} exact runs)", flush=True)
    print("=" * 90, flush=True)

    results = []
    hits = 0
    infeas = 0
    unknown = 0

    for n, regime, K, wlabel, wvec, tlim in jobs:
        res = solve_univ_cfz_cpsat(n=n, w_vec=wvec, K=K, regime=regime, time_limit=tlim, workers=4)
        rec = {"n": n, "regime": regime, "K": K, "wlabel": wlabel, "w": wvec, "tlim": tlim, **res}
        results.append(rec)
        st = res["status"]
        if st == "HIT":
            hits += 1
            print(f"  !!! HIT !!! n={n} {regime:18s} K={K} {wlabel:10s} ({res['sec']:5.2f}s) vals={res['vals']}", flush=True)
        elif st == "INFEASIBLE":
            infeas += 1
            print(
                f"  [UNSAT] n={n} {regime:18s} K={K} {wlabel:10s} ({res['sec']:5.2f}s, branches={res['branches']})",
                flush=True,
            )
        else:
            unknown += 1
            print(
                f"  [{st:7s}] n={n} {regime:18s} K={K} {wlabel:10s} ({res['sec']:5.2f}s, branches={res['branches']})",
                flush=True,
            )
        # Incremental checkpoint save
        with open(OUT_JSON, "w") as f:
            json.dump({"runs": results, "summary": {"hits": hits, "infeasible": infeas, "unknown": unknown}}, f, indent=2)

    print("=" * 90, flush=True)
    print(
        f"CP-SAT PUSH COMPLETE in {time.time()-t0:.1f}s | HITS={hits} | INFEASIBLE={infeas} | UNKNOWN={unknown} -> {OUT_JSON}",
        flush=True,
    )
    print("=" * 90, flush=True)


if __name__ == "__main__":
    main()
