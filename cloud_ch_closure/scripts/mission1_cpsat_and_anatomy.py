#!/usr/bin/env python3
"""Mission 1 Round 3:
1. OR-Tools CP-SAT hunter for strongly connected C_3-free 3slot-ONTO (B = A^2) digraphs on n=6..12
   with max a_i > 0 (and targeting H^1 = 0 and/or no-tight-rooted-set roots!).
2. Weighted 3slot-ONTO (integer vertex weights w_i >= 1 via blowup / direct weighted check) hunt!
3. Deep anatomy of:
   - the 153 general-(A,B) roots that PASSED Theorem C WITHOUT any tight rooted set (what exact
     partition / coordinate-difference subspace structure (U_v <= W_v) achieved sigma_i(J) = sum a_j?);
   - the 15 general-(A,B) roots that FAILED Theorem C (do they fail at ALL roots or only some?
     do they genuinely fail RowConstDet?);
   - searching specifically for ANY (A, B, m) where a GENUINELY NON-COORDINATE subspace beats
     every coordinate/partition subspace!
"""

from __future__ import annotations

import json
import random
import time

from ortools.sat.python import cp_model

from mission1_ncrank import (
    PRIMES,
    analyze_root,
    build_Dr_matrix,
    build_W_spaces,
    check_compatible,
    check_local_onto,
    check_tight_rooted_set,
    compute_slot_H1,
    eval_subspace_tuple,
    is_coordinate_subspace_tuple,
    make_reflexive,
    mod_rref,
    rel_mul,
    wong_extract_subspaces,
)
from mission1_deep_ncrank import is_girth_gt_q, is_sc, random_sc_qfree


def cpsat_find_sc_3slot_onto(n: int, want_h1_zero: bool = False, max_solutions: int = 25, seed: int = 42):
    """Use CP-SAT to find strongly connected C_3-free digraphs on n vertices with:
      3 * |N_i| >= |N_i A^2| for all i, AND sum_i (3*|N_i| - |N_i A^2|) >= 1!
    Enforces a directed Hamiltonian cycle OR strong connectivity via flow/reachability,
    plus symmetry breaking (or random objective to diversify!).
    """
    solutions = []
    rng = random.Random(seed)
    seen = set()

    for attempt in range(max_solutions * 3):
        if len(solutions) >= max_solutions:
            break
        model = cp_model.CpModel()
        # a[i][j] = 1 iff strict arc i -> j
        a = [[model.NewBoolVar(f"a_{i}_{j}") if i != j else None for j in range(n)] for i in range(n)]

        # No 2-cycles
        for i in range(n):
            for j in range(i + 1, n):
                model.Add(a[i][j] + a[j][i] <= 1)

        # No 3-cycles: a[i][j] + a[j][k] + a[k][i] <= 2
        for i in range(n):
            for j in range(n):
                if j == i:
                    continue
                for k in range(n):
                    if k == i or k == j:
                        continue
                    if i < j and i < k:
                        model.Add(a[i][j] + a[j][k] + a[k][i] <= 2)

        # Reachable in 1..2 steps (r2[i][j] = 1 iff j in i A^2 \ {i})
        r2 = [[None] * n for _ in range(n)]
        for i in range(n):
            for j in range(n):
                if i == j:
                    continue
                v = model.NewBoolVar(f"r2_{i}_{j}")
                r2[i][j] = v
                # r2[i][j] >= a[i][j]
                model.Add(v >= a[i][j])
                paths2 = [a[i][j]]
                for u in range(n):
                    if u == i or u == j:
                        continue
                    p2 = model.NewBoolVar(f"p2_{i}_{u}_{j}")
                    model.AddBoolAnd([a[i][u], a[u][j]]).OnlyEnforceIf(p2)
                    model.AddBoolOr([a[i][u].Not(), a[u][j].Not()]).OnlyEnforceIf(p2.Not())
                    paths2.append(p2)
                model.AddMaxEquality(v, paths2)

        # Reachable in 1..3 steps (r3[i][j] = 1 iff j in N_i A^2 = i A^3 \ {i})
        r3 = [[None] * n for _ in range(n)]
        for i in range(n):
            for j in range(n):
                if i == j:
                    continue
                v = model.NewBoolVar(f"r3_{i}_{j}")
                r3[i][j] = v
                paths3 = [r2[i][j]]
                for u in range(n):
                    if u == i or u == j:
                        continue
                    p3 = model.NewBoolVar(f"p3_{i}_{u}_{j}")
                    model.AddBoolAnd([a[i][u], r2[u][j]]).OnlyEnforceIf(p3)
                    model.AddBoolOr([a[i][u].Not(), r2[u][j].Not()]).OnlyEnforceIf(p3.Not())
                    paths3.append(p3)
                model.AddMaxEquality(v, paths3)

        # Degree constraints: delta^+ >= 1, and 3 * |N_i| >= |N_i A^2| for ALL i!
        a_slacks = []
        for i in range(n):
            deg_i = sum(a[i][j] for j in range(n) if j != i)
            r3_i = sum(r3[i][j] for j in range(n) if j != i)
            model.Add(deg_i >= 1)
            slack_i = model.NewIntVar(0, 3 * n, f"slack_{i}")
            model.Add(slack_i == 3 * deg_i - r3_i)
            a_slacks.append(slack_i)

        # Require at least one strict positive slack! (Also require min in-degree >= 1)
        model.Add(sum(a_slacks) >= 1)
        for j in range(n):
            model.Add(sum(a[i][j] for i in range(n) if i != j) >= 1)

        # Require strong connectivity via simple flow from vertex 0 (both forward and reverse!)
        # Forward flow from 0 to all other vertices:
        f_fwd = [[model.NewIntVar(0, n - 1, f"ff_{i}_{j}") if i != j else None for j in range(n)] for i in range(n)]
        f_rev = [[model.NewIntVar(0, n - 1, f"fr_{i}_{j}") if i != j else None for j in range(n)] for i in range(n)]
        for i in range(n):
            for j in range(n):
                if i != j:
                    model.Add(f_fwd[i][j] <= (n - 1) * a[i][j])
                    model.Add(f_rev[i][j] <= (n - 1) * a[i][j])
        for v in range(n):
            out_f = sum(f_fwd[v][j] for j in range(n) if j != v)
            in_f = sum(f_fwd[i][v] for i in range(n) if i != v)
            out_r = sum(f_rev[v][j] for j in range(n) if j != v)
            in_r = sum(f_rev[i][v] for i in range(n) if i != v)
            if v == 0:
                model.Add(out_f - in_f == n - 1)
                model.Add(in_r - out_r == n - 1)
            else:
                model.Add(in_f - out_f == 1)
                model.Add(out_r - in_r == 1)

        # Exclude already seen solutions
        for prev_adj in seen:
            lits = []
            for i in range(n):
                for j in range(n):
                    if i != j:
                        lits.append(a[i][j].Not() if prev_adj[i][j] else a[i][j])
            model.AddBoolOr(lits)

        # Random linear objective to explore diverse non-isomorphic structures (incl. high slack & dense)!
        obj_terms = []
        for i in range(n):
            obj_terms.append(rng.randint(1, 5) * a_slacks[i])
            for j in range(n):
                if i != j:
                    obj_terms.append(rng.randint(-3, 4) * a[i][j])
        model.Maximize(sum(obj_terms))

        solver = cp_model.CpSolver()
        solver.parameters.max_time_in_seconds = 5.0
        solver.parameters.random_seed = rng.randint(1, 10**6)
        status = solver.Solve(model)
        if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            break

        strict = [[(1 if (i != j and solver.Value(a[i][j])) else 0) for j in range(n)] for i in range(n)]
        key = tuple(tuple(r) for r in strict)
        if key in seen:
            continue
        seen.add(key)
        assert is_girth_gt_q(strict, 3) and is_sc(strict)
        A_r = make_reflexive(strict)
        B_r = rel_mul(A_r, A_r)
        ok_onto, a_vec = check_local_onto(A_r, B_r, 3)
        if ok_onto and max(a_vec) > 0:
            h1 = compute_slot_H1(strict)
            solutions.append((strict, a_vec, h1))

    return solutions


def extract_partition_of_subspace(ub: list[list[int]], kI: int, p: int):
    """If ub is generated by differences e_a - e_b, return the connected components (blocks of size >= 2)
    on Fin kI!"""
    parent = list(range(kI))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def union(x, y):
        rx, ry = find(x), find(y)
        if rx != ry:
            parent[rx] = ry

    d = len(ub)
    for a in range(kI):
        for b in range(a + 1, kI):
            ev = [0] * kI
            ev[a] = 1
            ev[b] = p - 1
            rk, _, _ = mod_rref(ub + [ev], p)
            if rk == d:
                union(a, b)
    blocks = {}
    for x in range(kI):
        blocks.setdefault(find(x), []).append(x)
    return [sorted(b) for b in blocks.values() if len(b) >= 2]


def dissect_general_AB_no_tight(rng: random.Random):
    """Dissect general compatible (A, B) with A <= B <= A^2 where NO tight rooted set exists at root_i:
    1. Inspect the EXACT partition witnesses (P_v) on passing roots!
    2. Inspect failing roots: check r=1,2,3 blowup coranks, check ALL roots of that graph, and test
       whether ANY graph fails at ALL roots!
    3. Test if ANY graph/root EVER exhibits a genuinely NON-COORDINATE optimal shrunk subspace!
    """
    print("\n--- PHASE 2: Dissecting General Compatible (A, B) No-Tight-Set Passes & Failures ---")
    p = PRIMES[0]
    p2 = PRIMES[1]
    pass_examples = []
    fail_examples = []
    all_roots_fail_examples = []
    non_coord_examples = []

    for n in [5, 6, 7]:
        for t in range(300):
            strict = random_sc_qfree(n, 3, rng.uniform(0.35, 0.9), rng)
            if strict is None:
                continue
            A_r = make_reflexive(strict)
            A2_r = rel_mul(A_r, A_r)
            B_r = [row[:] for row in A_r]
            for i in range(n):
                for j in range(n):
                    if A2_r[i][j] and not A_r[i][j] and rng.random() < 0.6:
                        B_r[i][j] = 1
            if not check_compatible(A_r, B_r):
                continue
            ok_onto, a_vec = check_local_onto(A_r, B_r, 3)
            if not ok_onto or max(a_vec) == 0:
                continue

            # Check ALL roots
            root_statuses = []
            for rt in range(n):
                if a_vec[rt] == 0:
                    root_statuses.append(("ZERO", rt, None))
                    continue
                has_tight, tx = check_tight_rooted_set(A_r, B_r, 3, rt)
                if has_tight:
                    root_statuses.append(("TIGHT", rt, tx))
                    continue
                info = analyze_root(A_r, B_r, 3, rt, a_vec, rng, full_subset_limit=10)
                if info["passed"]:
                    root_statuses.append(("PASS_NO_TIGHT", rt, info))
                    if not info.get("is_coord", True):
                        non_coord_examples.append((n, strict, B_r, rt, a_vec, info))
                    if len(pass_examples) < 5:
                        # Re-extract exact U_bases for inspection
                        J = info["best_J"]
                        c1, sig, U_b, ex = wong_extract_subspaces(A_r, B_r, 3, rt, J, p, rng)
                        I_list, F_v, W_b = build_W_spaces(A_r, rt, J)
                        kI = len(I_list)
                        parts = [extract_partition_of_subspace(ub, kI, p) for ub in U_b]
                        full_score = eval_subspace_tuple(W_b, B_r, 3, kI, p)
                        pass_examples.append((n, strict, B_r, rt, a_vec, J, I_list, info["target"], sig, full_score, parts, F_v))
                else:
                    root_statuses.append(("FAIL", rt, info))
                    if len(fail_examples) < 5:
                        fail_examples.append((n, strict, B_r, rt, a_vec, info))

            # Did ALL roots with a_i > 0 fail? Did ALL roots fail (meaning a_i > 0 for all i)?
            if all(st[0] == "FAIL" for st in root_statuses):
                all_roots_fail_examples.append((n, strict, B_r, a_vec))

    print(f"  General (A,B) sweep: pass_examples={len(pass_examples)}, fail_examples={len(fail_examples)}, all_roots_fail={len(all_roots_fail_examples)}, non_coord={len(non_coord_examples)}")

    for idx, ex in enumerate(pass_examples[:3]):
        n, strict, B_r, rt, a_vec, J, I_list, target, sig, full_sc, parts, F_v = ex
        print(f"\n  [PASS WITHOUT TIGHT ROOTED SET #{idx+1}] n={n}, root={rt}, a={a_vec}, J={J}, I={I_list}")
        print(f"    target={target}, sigma_extracted={sig}, full_W_score={full_sc} (delta={sig - full_sc})")
        for v in range(n):
            if F_v[v]:
                # Compare F_v[v] (full W_v partition) vs extracted U_v partition!
                fv_names = [I_list[pos] for pos in F_v[v]]
                pv_names = [[I_list[pos] for pos in blk] for blk in parts[v]]
                marker = "  <-- PROPER SUBSPACE!" if len(parts[v]) != 1 or len(parts[v][0]) != len(F_v[v]) else ""
                print(f"    v={v}: F_v={fv_names} -> U_v blocks={pv_names}{marker}")

    for idx, ex in enumerate(fail_examples[:3]):
        n, strict, B_r, rt, a_vec, info = ex
        J = info["best_J"]
        # Check r=1, 2, 3 blowups
        coranks = []
        for r in [1, 2, 3]:
            mat, nr, nc, _, _, _ = build_Dr_matrix(make_reflexive(strict), B_r, 3, rt, J, r, p2, rng)
            rk, _, _ = mod_rref(mat, p2)
            coranks.append((r, (nc - rk) / r))
        print(f"\n  [FAIL ROOT IN GENERAL (A,B) #{idx+1}] n={n}, root={rt}, a={a_vec}, best_J={J}, target={info['target']}, sig_lo={info['sigma_lower']}, blowup_coranks={coranks}")
        # Check if B_r == A^2!
        A_r = make_reflexive(strict)
        A2_r = rel_mul(A_r, A_r)
        missing_A2 = [(i, j) for i in range(n) for j in range(n) if A2_r[i][j] and not B_r[i][j]]
        print(f"    missing arcs from A^2 in B: {len(missing_A2)} ({missing_A2[:8]})")


def main():
    t0 = time.time()
    rng = random.Random(20270105)
    print("=" * 78)
    print("MISSION 1 ROUND 3: CP-SAT SC 3SLOT-ONTO HUNTER & SUBSPACE ANATOMY")
    print("=" * 78)

    print("\n--- PHASE 1: CP-SAT Hunt for Strongly Connected 3slot-ONTO (B = A^2, a_max > 0) ---")
    all_found = []
    for n in [6, 7, 8, 9, 10]:
        sols = cpsat_find_sc_3slot_onto(n, max_solutions=20, seed=100 + n)
        no_tight_cnt = 0
        no_tight_pass = 0
        no_tight_fail = 0
        non_coord_cnt = 0
        h1_zero_cnt = 0
        for strict, a_vec, h1 in sols:
            if h1 == 0:
                h1_zero_cnt += 1
            A_r = make_reflexive(strict)
            B_r = rel_mul(A_r, A_r)
            for rt in range(n):
                if a_vec[rt] == 0:
                    continue
                ht, _ = check_tight_rooted_set(A_r, B_r, 3, rt)
                if not ht:
                    no_tight_cnt += 1
                    info = analyze_root(A_r, B_r, 3, rt, a_vec, rng, full_subset_limit=10)
                    if info["passed"]:
                        no_tight_pass += 1
                        if not info.get("is_coord", True):
                            non_coord_cnt += 1
                            print(f"    *** B=A^2 NON-COORD WITNESS! n={n}, rt={rt}, a={a_vec}, {info['coord_status']} ***")
                    else:
                        no_tight_fail += 1
                        print(f"    *** B=A^2 ROOT FAIL! n={n}, H1={h1}, rt={rt}, a={a_vec}, sig={info['sigma_lower']}/{info['target']}, r1={info['corank_r1']} ***")
                    all_found.append((n, h1, strict, rt, a_vec, info))
        sample_a = [s[1] for s in sols[:3]]
        print(f"  n={n:2d}: CP-SAT found {len(sols):2d} SC 3slot-ONTO(a>0) graphs (H1=0: {h1_zero_cnt}), sample a={sample_a}, no_tight={no_tight_cnt} (pass={no_tight_pass}, fail={no_tight_fail}, non_coord={non_coord_cnt})")

    # Inspect any B=A^2 no-tight cases in full detail!
    for idx, (n, h1, strict, rt, a_vec, info) in enumerate(all_found[:5]):
        A_r = make_reflexive(strict)
        B_r = rel_mul(A_r, A_r)
        J = info["best_J"]
        c1, sig, U_b, ex = wong_extract_subspaces(A_r, B_r, 3, rt, J, PRIMES[0], rng)
        I_list, F_v, W_b = build_W_spaces(A_r, rt, J)
        kI = len(I_list)
        parts = [extract_partition_of_subspace(ub, kI, PRIMES[0]) for ub in U_b]
        full_sc = eval_subspace_tuple(W_b, B_r, 3, kI, PRIMES[0])
        print(f"\n  [B=A^2 NO-TIGHT-SET CASE #{idx+1}] n={n}, H1={h1}, root={rt}, a={a_vec}, passed={info['passed']}")
        print(f"    J={J}, target={info['target']}, sigma={sig}, full_W_score={full_sc}, coord={info['coord_status']}")
        for v in range(n):
            if F_v[v]:
                fv_names = [I_list[pos] for pos in F_v[v]]
                pv_names = [[I_list[pos] for pos in blk] for blk in parts[v]]
                print(f"    v={v}: F_v={fv_names} -> U_v blocks={pv_names}")

    dissect_general_AB_no_tight(rng)
    print(f"\nMission 1 Round 3 complete in {time.time() - t0:.1f}s")


if __name__ == "__main__":
    main()
