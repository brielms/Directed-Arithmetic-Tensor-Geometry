#!/usr/bin/env python3
r"""W2-B Script 3: Hard Strongly Connected 3slot-ONTO (B = A^2) Crucible (n = 8..22),
Weighted Blowups of the 7-Vertex L3 > L1 Witness, Rigid H^1=0 Hunt (n = 13..16),
and SING_IN_A Counterexample Check.

Tests:
1. Carbon #1's Twisted C4[T3] (n=12), Twisted C4[T4] (n=16), Twisted C4[K2,2] (n=16),
   Twisted C5[T3] (n=15), Twisted C4[T5] (n=20), Twisted Circ7[T3] (n=21):
   systematically deleting / twisting cross-arcs between layers to preserve C_3-free + SC + 3slot-ONTO
   while attempting to kill small tight sets (2-/3-vertex tight rooted sets)!
2. Weighted blowups (both independent and transitive fibers) of the 7-vertex L3 > L1 witness!
3. CP-SAT hunt for SC C_3-free 3slot-ONTO (B = A^2) graphs on n = 10..16 targeting:
   - H^1 = 0 (rigid beyond Astra #5's n <= 12 impossibility!),
   - min a_i >= 1 (ALL a_i > 0, killing all 1-vertex tight sets!),
   - no 2-vertex / 3-vertex tight sets!
4. Explicit test of the SING_IN_A ([i]={i}, i in A(J^<(i)), K_i not<= L_{J^<(i)}) construction
   on compatible (A, B) with explicit det(P + t Delta) non-constancy verification!
"""

from __future__ import annotations

import json
import random
import sys
import time

from ortools.sat.python import cp_model

sys.path.insert(0, "cloud_ch_closure/scripts")

from mission1_ncrank import (
    PRIMES,
    build_W_spaces,
    check_compatible,
    check_local_onto,
    check_tight_rooted_set,
    circulant,
    compute_slot_H1,
    eval_subspace_tuple,
    is_coordinate_subspace_tuple,
    lex_blowup,
    make_reflexive,
    mod_rref,
    rel_mul,
    wong_extract_subspaces,
)
from mission1_deep_ncrank import is_girth_gt_q, is_sc
from w2_b_dm_bridge import build_left_kernel_basis, compute_dm_structure, sample_generic_G


def transitive_tournament(k: int) -> list[list[int]]:
    return [[1 if i < j else 0 for j in range(k)] for i in range(k)]


def independent_set(k: int) -> list[list[int]]:
    return [[0] * k for _ in range(k)]


def oriented_k22() -> list[list[int]]:
    # Bipartite DAG K_{2,2}: {0,1} -> {2,3}
    return [
        [0, 0, 1, 1],
        [0, 0, 1, 1],
        [0, 0, 0, 0],
        [0, 0, 0, 0],
    ]


def check_small_tight_rooted_sets(A_refl, B_refl, m: int, root_i: int, max_size: int = 5):
    r"""Fast check for tight rooted sets (L0: d(X)=0, L0+: d_root(X,i)=0) up to size max_size,
    plus full check if |cands| <= 14."""
    n = len(A_refl)
    cands = [j for j in range(n) if j != root_i and not A_refl[j][root_i]]
    A_masks = [sum((1 << u) for u in range(n) if A_refl[v][u]) for v in range(n)]
    B_masks = [sum((1 << u) for u in range(n) if B_refl[v][u]) for v in range(n)]
    AB = rel_mul(A_refl, B_refl)
    AB_masks = [sum((1 << u) for u in range(n) if AB[v][u]) for v in range(n)]
    k = m - 1

    # Check singletons first, then pairs, etc.
    import itertools

    lim = len(cands) if len(cands) <= 13 else min(len(cands), max_size - 1)
    best_l0 = None
    best_l0p = None
    for r_sz in range(0, lim + 1):
        for sub in itertools.combinations(cands, r_sz):
            xa = A_masks[root_i]
            xab = AB_masks[root_i]
            for j in sub:
                xa |= A_masks[j]
                xab |= AB_masks[j]
            dX = m * xa.bit_count() - xab.bit_count() - k * (1 + r_sz)
            if dX == 0 and best_l0 is None:
                best_l0 = [root_i] + list(sub)
            # Check d_root = m*|XI| - |YI| - k*|J|
            xi = xa & ~(1 << root_i)
            yi = 0
            tmp = xi
            while tmp:
                lsb = tmp & -tmp
                v = lsb.bit_length() - 1
                yi |= B_masks[v]
                tmp ^= lsb
            droot = m * xi.bit_count() - yi.bit_count() - k * r_sz
            if droot == 0 and best_l0p is None:
                best_l0p = [root_i] + list(sub)
            if best_l0 is not None:
                return best_l0, best_l0p
    return best_l0, best_l0p


def check_full_V_minus_i_and_wong(A_refl, B_refl, m: int, root_i: int, a_vec: list[int], rng: random.Random):
    r"""Test J = V \ {root_i} and J = non-in-neighbors via full-W (L1) and Wong extraction (L3/L4)."""
    n = len(A_refl)
    p = PRIMES[0]
    others = [j for j in range(n) if j != root_i]
    non_in = [j for j in others if not A_refl[j][root_i]]
    # Also test J = all j with a_j == 0, and a few random J
    zero_j = [j for j in others if a_vec[j] == 0]
    cand_Js = []
    for J in [non_in, others, zero_j]:
        if J and J not in cand_Js:
            cand_Js.append(J)
    for J in cand_Js:
        target = a_vec[root_i] + sum(a_vec[j] for j in J)
        I_list, _, W_b = build_W_spaces(A_refl, root_i, J)
        sc_w = eval_subspace_tuple(W_b, B_refl, m, len(I_list), p)
        if sc_w >= target:
            return "L1", J, sc_w, target, True
    # Try Wong on non_in and others
    best_info = ("FAIL", None, -10**9, 0, True)
    for J in cand_Js[:2]:
        target = a_vec[root_i] + sum(a_vec[j] for j in J)
        c1, sig_lo, U_b, exact = wong_extract_subspaces(A_refl, B_refl, m, root_i, J, p, rng)
        if sig_lo >= target:
            is_c, msg = is_coordinate_subspace_tuple(U_b, 1 + len(J), p)
            lvl = "L3" if is_c else "L4"
            return lvl, J, sig_lo, target, is_c
        if sig_lo - target > best_info[2] - best_info[3]:
            best_info = ("FAIL", J, sig_lo, target, True)
    return best_info


def test_twisted_blowups(rng: random.Random):
    print("=" * 78)
    print("PART 1: TWISTED C4[T3], C4[K2,2]-TWIST, C4[T4], C5[T3], C4[T5] (n = 12..20, B = A^2)")
    print("=" * 78)
    c4 = circulant(4, [1])
    c5 = circulant(5, [1])
    t3 = transitive_tournament(3)
    t4 = transitive_tournament(4)
    t5 = transitive_tournament(5)
    k22 = oriented_k22()

    families = [
        ("C4[T3]", lex_blowup(c4, [t3, t3, t3, t3]), 4, 3),
        ("C4[K2,2]", lex_blowup(c4, [k22, k22, k22, k22]), 4, 4),
        ("C4[T4]", lex_blowup(c4, [t4, t4, t4, t4]), 4, 4),
        ("C5[T3]", lex_blowup(c5, [t3, t3, t3, t3, t3]), 5, 3),
        ("C4[T5]", lex_blowup(c4, [t5, t5, t5, t5]), 4, 5),
    ]

    summary = {}
    hard_hits = []

    for fname, base, n_layers, fsz in families:
        n = len(base)
        # Identify cross-layer arcs vs internal fiber arcs
        cross_edges = []
        int_edges = []
        for i in range(n):
            li = i // fsz
            for j in range(n):
                if base[i][j]:
                    lj = j // fsz
                    if li == lj:
                        int_edges.append((i, j))
                    else:
                        cross_edges.append((i, j))

        # Generate twisted variants:
        # 1) Original base
        # 2) Cyclic/permutation-twisted deletions of cross-arcs (keeping C_3-free, SC, and hunting 3slot-ONTO!)
        # 3) Random greedy twisting (delete cross-arcs or reverse/delete internal arcs while keeping 3slot-ONTO!)
        variants = [("base", base)]

        # Structured twists: for each layer l, delete a bijection (perfect matching or shifted matching)
        # of cross arcs between layer l and layer (l+1) mod n_layers!
        for shift in range(fsz):
            g = [r[:] for r in base]
            for l in range(n_layers):
                l2 = (l + 1) % n_layers
                for k_idx in range(fsz):
                    u = l * fsz + k_idx
                    v = l2 * fsz + ((k_idx + shift) % fsz)
                    g[u][v] = 0
            variants.append((f"match_del_s{shift}", g))

        # Double-matching twist (delete 2 matchings between layers for fsz >= 4)
        if fsz >= 4:
            for s1 in range(fsz):
                for s2 in range(s1 + 1, fsz):
                    g = [r[:] for r in base]
                    for l in range(n_layers):
                        l2 = (l + 1) % n_layers
                        for k_idx in range(fsz):
                            u = l * fsz + k_idx
                            g[u][l2 * fsz + ((k_idx + s1) % fsz)] = 0
                            g[u][l2 * fsz + ((k_idx + s2) % fsz)] = 0
                    variants.append((f"2match_del_{s1}_{s2}", g))

        # Asymmetric/random greedy twists: start from base, greedily delete random cross/internal arcs
        # that preserve SC + 3slot-ONTO, trying to MAXIMIZE min(a_i) and MINIMIZE number of tight sets!
        for t in range(120):
            g = [r[:] for r in base]
            cand_edges = cross_edges[:] + int_edges[:]
            rng.shuffle(cand_edges)
            del_budget = rng.randint(2, max(4, len(cross_edges) // 2))
            deleted = 0
            for u, v in cand_edges:
                if deleted >= del_budget:
                    break
                g[u][v] = 0
                if not is_sc(g):
                    g[u][v] = 1
                    continue
                A_r = make_reflexive(g)
                B_r = rel_mul(A_r, A_r)
                ok_onto, _ = check_local_onto(A_r, B_r, 3)
                if not ok_onto:
                    g[u][v] = 1
                    continue
                deleted += 1
            variants.append((f"greedy_twist_{t}", g))

        onto_cnt = 0
        all_pos_a_cnt = 0
        h1_zero_cnt = 0
        no_l0_roots = 0
        no_l0p_roots = 0
        no_l1_roots = 0
        thmC_fail_roots = 0
        min_h1 = 10**9

        for vname, strict in variants:
            if not is_girth_gt_q(strict, 3) or not is_sc(strict):
                continue
            A_r = make_reflexive(strict)
            B_r = rel_mul(A_r, A_r)
            ok_onto, a_vec = check_local_onto(A_r, B_r, 3)
            if not ok_onto or max(a_vec) == 0:
                continue
            onto_cnt += 1
            if min(a_vec) > 0:
                all_pos_a_cnt += 1
            h1 = compute_slot_H1(strict)
            if h1 < min_h1:
                min_h1 = h1
            if h1 == 0:
                h1_zero_cnt += 1
                print(f"  *** RIGID H^1=0 FOUND!! {fname}/{vname} (n={n}, a={a_vec}) ***")

            # Check roots with a_i > 0
            for rt in range(n):
                if a_vec[rt] == 0:
                    continue
                l0, l0p = check_small_tight_rooted_sets(A_r, B_r, 3, rt, max_size=4)
                if l0 is None:
                    no_l0_roots += 1
                    if l0p is None:
                        no_l0p_roots += 1
                        lvl, best_J, sc, tgt, is_c = check_full_V_minus_i_and_wong(A_r, B_r, 3, rt, a_vec, rng)
                        if lvl != "L1":
                            no_l1_roots += 1
                            print(
                                f"  *** HARD B=A^2 ROOT! {fname}/{vname} (n={n}, H1={h1}, rt={rt}, a={a_vec}): "
                                f"lvl={lvl}, sc={sc}/{tgt}, is_coord={is_c} ***"
                            )
                            hard_hits.append(
                                {
                                    "family": fname, "variant": vname, "n": n, "h1": h1,
                                    "root": rt, "a_vec": a_vec, "lvl": lvl, "sc": sc, "tgt": tgt,
                                    "strict": strict,
                                }
                            )
                            if lvl == "FAIL":
                                thmC_fail_roots += 1

        summary[fname] = {
            "n": n, "onto_cnt": onto_cnt, "all_pos_a_cnt": all_pos_a_cnt,
            "min_h1": min_h1, "h1_zero_cnt": h1_zero_cnt,
            "no_l0_roots": no_l0_roots, "no_l0p_roots": no_l0p_roots,
            "no_l1_roots": no_l1_roots, "thmC_fail_roots": thmC_fail_roots,
        }
        print(
            f"  {fname:10s} (n={n:2d}): onto={onto_cnt:3d}, all_a>0={all_pos_a_cnt:3d}, "
            f"min_H1={min_h1:2d} (H1=0: {h1_zero_cnt}), no_L0={no_l0_roots}, "
            f"no_L0+={no_l0p_roots}, no_L1={no_l1_roots}, ThmC_FAIL={thmC_fail_roots}"
        )

    return summary, hard_hits


def test_7v_witness_blowups(rng: random.Random):
    print("\n" + "=" * 78)
    print("PART 2: WEIGHTED BLOWUPS (INDEPENDENT & TRANSITIVE FIBERS) OF 7-VERTEX L3 > L1 WITNESS")
    print("=" * 78)
    with open("cloud_ch_closure/scripts/mission1_l234_witnesses.json") as f:
        w = json.load(f)[0]
    strict7 = w["strict"]
    B7 = w["B_r"]

    # Blow up both (A, B) with independent fibers AND transitive fibers!
    # For independent fibers of sizes w_vec: A' = lex_blowup(strict7, [I_{w_i}]), B' = blowup of B7
    # (reflexive diagonal inside each fiber + full bipartite block for strict B7[i][j]=1).
    # For transitive fibers: replace I_{w_i} with T_{w_i}, and inside fiber B'[u,v] = T_{w_i}[u,v] or 1 (u<=v)!
    configs = [
        ("indep_2222222", [2, 2, 2, 2, 2, 2, 2], False),
        ("indep_1112112", [1, 1, 1, 2, 1, 1, 2], False),
        ("indep_2111222", [2, 1, 1, 1, 2, 2, 2], False),
        ("indep_1221111", [1, 2, 2, 1, 1, 1, 1], False),
        ("trans_1112112", [1, 1, 1, 2, 1, 1, 2], True),
        ("trans_2112112", [2, 1, 1, 2, 1, 1, 2], True),
        ("trans_2222222", [2, 2, 2, 2, 2, 2, 2], True),
        ("trans_1121111", [1, 1, 2, 1, 1, 1, 1], True),
    ]

    for cname, sizes, is_trans in configs:
        fibers = [transitive_tournament(s) if is_trans else independent_set(s) for s in sizes]
        strict_b = lex_blowup(strict7, fibers)
        A_r = make_reflexive(strict_b)
        N = len(A_r)
        # Build lifted B_r preserving compatibility!
        offsets = []
        cur = 0
        for s in sizes:
            offsets.append(cur)
            cur += s
        B_r = [[0] * N for _ in range(N)]
        for i in range(7):
            for j in range(7):
                if i == j:
                    for a in range(sizes[i]):
                        for b in range(sizes[i]):
                            if a == b or (is_trans and a < b):
                                B_r[offsets[i] + a][offsets[i] + b] = 1
                elif B7[i][j]:
                    for a in range(sizes[i]):
                        for b in range(sizes[j]):
                            B_r[offsets[i] + a][offsets[j] + b] = 1
        compat = check_compatible(A_r, B_r)
        ok_onto, a_vec = check_local_onto(A_r, B_r, 3)
        # Test root = first copy of vertex 6 (offsets[6])!
        rt = offsets[6]
        if compat and ok_onto and a_vec[rt] > 0:
            # Check full-W on J = V \ {rt} and check Wong!
            others = [j for j in range(N) if j != rt]
            tgt = sum(a_vec)
            I_list, _, W_b = build_W_spaces(A_r, rt, others)
            sc_w = eval_subspace_tuple(W_b, B_r, 3, len(I_list), PRIMES[0])
            c1, sig_lo, U_b, exact = wong_extract_subspaces(A_r, B_r, 3, rt, others, PRIMES[0], rng)
            is_c, msg = is_coordinate_subspace_tuple(U_b, len(I_list), PRIMES[0]) if sig_lo >= tgt else (True, "fail")
            print(
                f"  {cname:16s} (N={N:2d}): compat={compat}, onto={ok_onto}, a[rt6]={a_vec[rt]}, "
                f"sum_a={tgt}, fullW={sc_w}, Wong={sig_lo} (c1={c1}), is_coord={is_c} ({msg[:35]})"
            )
        else:
            print(f"  {cname:16s} (N={N:2d}): compat={compat}, onto={ok_onto}, a_min={min(a_vec)}, a[rt6]={a_vec[rt]}")


def test_cpsat_hard_b_eq_a2(rng: random.Random):
    print("\n" + "=" * 78)
    print("PART 3: CP-SAT HUNT FOR HARD SC 3SLOT-ONTO (B = A^2) ON n = 10..15 (ALL a_i > 0 / NO SMALL TIGHT)")
    print("=" * 78)
    # Wait: if min a_i >= 1 (ALL a_i >= 1!), then NO 1-vertex tight set exists!
    # Does ANY SC C_3-free 3slot-ONTO (B = A^2) graph on n = 8..15 satisfy min a_i >= 1?!
    # CHECK THAT WITH CP-SAT!! Because remember:
    # In a QSlotMinimalCE 3 A (with L_tight = {empty, V}), EVERY vertex MUST satisfy a_i >= 1!
    for n in [8, 9, 10, 11, 12, 13, 14]:
        for mode in ["all_a_ge_1", "high_slack_sc"]:
            if mode == "high_slack_sc" and n < 11:
                continue
            model = cp_model.CpModel()
            a = [[model.NewBoolVar(f"a_{i}_{j}") if i != j else None for j in range(n)] for i in range(n)]
            for i in range(n):
                for j in range(i + 1, n):
                    model.Add(a[i][j] + a[j][i] <= 1)
            for i in range(n):
                for j in range(n):
                    if j == i:
                        continue
                    for k in range(n):
                        if k == i or k == j:
                            continue
                        if i < j and i < k:
                            model.Add(a[i][j] + a[j][k] + a[k][i] <= 2)

            r2 = [[None] * n for _ in range(n)]
            for i in range(n):
                for j in range(n):
                    if i == j:
                        continue
                    v = model.NewBoolVar(f"r2_{i}_{j}")
                    r2[i][j] = v
                    paths2 = [a[i][j]]
                    for u in range(n):
                        if u == i or u == j:
                            continue
                        p2 = model.NewBoolVar(f"p2_{i}_{u}_{j}")
                        model.AddBoolAnd([a[i][u], a[u][j]]).OnlyEnforceIf(p2)
                        model.AddBoolOr([a[i][u].Not(), a[u][j].Not()]).OnlyEnforceIf(p2.Not())
                        paths2.append(p2)
                    model.AddMaxEquality(v, paths2)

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

            slacks = []
            for i in range(n):
                deg_i = sum(a[i][j] for j in range(n) if j != i)
                r3_i = sum(r3[i][j] for j in range(n) if j != i)
                model.Add(deg_i >= 1)
                model.Add(sum(a[j][i] for j in range(n) if j != i) >= 1)
                lb = 1 if mode == "all_a_ge_1" else 0
                sl = model.NewIntVar(lb, 3 * n, f"sl_{i}")
                model.Add(sl == 3 * deg_i - r3_i)
                slacks.append(sl)

            if mode == "high_slack_sc":
                model.Add(sum(slacks) >= 4)

            # Strong connectivity via flow from 0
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

            solver = cp_model.CpSolver()
            solver.parameters.max_time_in_seconds = 12.0 if mode == "all_a_ge_1" else 6.0
            solver.parameters.num_search_workers = 4
            status = solver.Solve(model)
            st_name = solver.StatusName(status)
            if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
                strict = [[(1 if (i != j and solver.Value(a[i][j])) else 0) for j in range(n)] for i in range(n)]
                A_r = make_reflexive(strict)
                B_r = rel_mul(A_r, A_r)
                ok_onto, a_vec = check_local_onto(A_r, B_r, 3)
                h1 = compute_slot_H1(strict)
                # Check all roots for L0!
                no_l0 = []
                for rt in range(n):
                    if a_vec[rt] > 0:
                        l0, l0p = check_small_tight_rooted_sets(A_r, B_r, 3, rt, max_size=5)
                        if l0 is None:
                            no_l0.append((rt, l0p))
                print(
                    f"  n={n:2d} [{mode:13s}]: {st_name:10s} onto={ok_onto}, H1={h1}, "
                    f"a={a_vec}, no_L0_roots={no_l0}"
                )
            else:
                print(f"  n={n:2d} [{mode:13s}]: {st_name}")


def test_sing_in_a_construction(rng: random.Random):
    print("\n" + "=" * 78)
    print("PART 4: TESTING SING_IN_A ([i]={i}, i in A(J^<(i)), K_i NOT<= L_{J^<(i)}) CONSTRUCTION!")
    print("=" * 78)
    # Hunt via fast random compatible (A, B) with transitive triangles for ANY graph with
    # is_singleton_DM=True AND Ki_in_LJlt=False!
    p = PRIMES[0]
    found = None
    tested = 0
    for n in [5, 6, 7]:
        for _ in range(500):
            # Build random SC C_3-free graph biased toward transitive triangles!
            # Use a 4-cycle blowup with transitive triangles inside layers + cross arcs!
            strict = [[0] * n for _ in range(n)]
            # Start with Hamiltonian cycle 0->1->...->n-1->0
            for i in range(n):
                strict[i][(i + 1) % n] = 1
            # Add random C_3-free chords (preferring transitive triangles u->v->w + u->w!)
            pairs = [(i, j) for i in range(n) for j in range(n) if i != j and not strict[i][j] and not strict[j][i]]
            rng.shuffle(pairs)
            for u, v in pairs:
                if rng.random() < 0.45:
                    strict[u][v] = 1
                    if not is_girth_gt_q(strict, 3):
                        strict[u][v] = 0
            A_r = make_reflexive(strict)
            A2_r = rel_mul(A_r, A_r)
            B_r = [r[:] for r in A_r]
            prob = rng.uniform(0.15, 0.85)
            for i in range(n):
                for j in range(n):
                    if A2_r[i][j] and not A_r[i][j] and rng.random() < prob:
                        B_r[i][j] = 1
            if not check_compatible(A_r, B_r):
                continue
            ok_onto, a_vec = check_local_onto(A_r, B_r, 3)
            if not ok_onto or max(a_vec) == 0:
                continue
            res = compute_dm_structure(A_r, B_r, 3, 1, p, rng)
            if not res["has_rado_pq"] or not res["dims_L_ok"]:
                continue
            tested += 1
            for i in range(n):
                ri = res["root_info"][i]
                if ri["is_singleton_DM"] and not ri["Ki_in_LJlt"]:
                    found = (n, strict, B_r, i, a_vec, res)
                    print(f"  *** FOUND SING_IN_A COUNTEREXAMPLE!! n={n}, root={i}, a={a_vec}, ri={ri} ***")
                    break
            if found:
                break
        if found:
            break
    print(f"  SING_IN_A hunt tested {tested} PQ-admitting graphs; found={found is not None}")
    if found:
        n, strict, B_r, i, a_vec, res = found
        with open("cloud_ch_closure/scripts/w2_b_sing_in_a.json", "w") as f:
            json.dump({"n": n, "strict": strict, "B_r": B_r, "root": i, "a_vec": a_vec, "ri": res["root_info"][i], "tight_sets": res["tight_sets"]}, f, indent=2)


if __name__ == "__main__":
    t0 = time.time()
    rng = random.Random(20270220)
    summary, hard_hits = test_twisted_blowups(rng)
    test_7v_witness_blowups(rng)
    test_cpsat_hard_b_eq_a2(rng)
    test_sing_in_a_construction(rng)
    print(f"\nDone in {time.time() - t0:.1f}s")
